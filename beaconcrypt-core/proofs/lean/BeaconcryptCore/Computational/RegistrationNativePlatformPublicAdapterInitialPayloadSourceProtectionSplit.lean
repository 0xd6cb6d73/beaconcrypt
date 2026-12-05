-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTarget
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionPublicTuple
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityTarget
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityInitialized
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceHonestRecipient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceInitialTarget
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentityExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionExecution
/-! The unchanged broad initial-payload event yields a literal original preclear root protected by the actual retained owner scalar, or an explicit original-source changed-prekey witness. Actual cold/current/frozen owner coherence is derived internally. The changed-prekey probability must still be charged to the source origin reduction before a cryptographic replacement. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionSplit
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick note Request)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)


local notation "wire" => RegistrationNativeConcreteCodec.wire
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire

theorem initialized
    (shortRejects : ∀ (publicKey : PqxdhEd25519EufCma.Ed25519PublicKey) bytes,
      bytes.length < 64 → setup.source.crypto.verify publicKey.toList bytes = none)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.Spec (source := source) (KemSK := KemSK)) A)
    (result : A × RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.State (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.handler configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds bit) work).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)))
    (dispatch : RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Dispatch R)
    (selected : result.2.1.2.1.initial.selected = some dispatch)
    (eligible : RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.J setup.source.crypto
      (RegistrationNativeWire.ledgerCodec canonical) dispatch.target) :
    ∃ (frozen : RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.Base (n := n) configuration ready.initial.created ready.initial.credential)
      (authentication : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.Receipt)
      (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (decoded : registration.InitPacket)
      (keys : PqxdhEd25519EufCma.Ed25519PublicKey × PqxdhEd25519EufCma.Phase1KeyTuple)
      (accepted : agreement.ServerAgreement)
      (birth : RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace
        ((RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)) ×
          RegistrationNativePlatformPublicAdapterArchivalRootService.State))
      (receipt : RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt.Receipt
        (n := n) (source := source) (KemSK := KemSK) (P := P) setup.source setup.hmac accepted birth),
      result.2.1.2.2 = some frozen ∧
      (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.scan frozen.2
        RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty).tokens dispatch.session = some authentication ∧
      frozen.1.1.1.1.beacons[index]? = some owner ∧
      RegistrationNativeWire.readInit wire (TranscriptAuthParts.absSlice authentication.packet) = some decoded ∧
      PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate decoded) = some keys ∧
      (RegistrationRootInput.candidate decoded).identityKey = PqxdhEd25519EufCma.encodedIdentity (setup.joint.publicKeys owner.identitySeed).ed25519 ∧
      receipt.root ∈ result.2.1.1.2.2.roots ∧
      authentication.registration = (⟨accepted⟩ : peer.ConsumedRegistration) ∧
      authentication.callback = receipt.root.sourceOrdinal ∧
      receipt.root.callback = some (.inl (.inr (.accept authentication.packet))) ∧
      (RegistrationNativeRelatedFamily.Protected
          (setup.joint.staticDh ready.initial.created.seed (setup.dh.publicKey owner.prekeyScalar))
          (PqxdhRefinement.absBytes receipt.root.request.input) ∨
        ∃ decodedKeys, PqxdhEd25519EufCma.acceptPhase1Candidate setup.joint.verify (RegistrationRootInput.candidate decoded) =
            some ((setup.joint.publicKeys owner.identitySeed).ed25519, decodedKeys) ∧
          decodedKeys.prekey ≠ PqxdhPhase2InputBytes.word owner.prekeyPublic) := by
  obtain ⟨frozen, authentication, index, owner, decoded, keys, accepted, birth, receipt,
      stored, recorded, found, decodedRun, verified, encoding, present, registrationEq, ordinal, callback, guarded⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTarget.initialized configuration objects ensureInit serverEd
      identityIndex identifier rng correct previous packet ready returned bounds bit work result supported dispatch selected eligible
  have maintained := RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersExecution.initialized
    configuration objects ensureInit serverEd identityIndex identifier rng correct previous packet ready returned bounds bit work result supported
  have owners := RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersExecution.saved
    configuration ready.initial.created ready.initial.credential result.2 maintained frozen stored
  have coherent := owners.2 owner (List.mem_of_getElem? found)
  have branches := RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionPublicTuple.split
    setup shortRejects (RegistrationRootInput.candidate decoded) keys owner verified encoding coherent
  refine ⟨frozen, authentication, index, owner, decoded, keys, accepted, birth, receipt,
    stored, recorded, found, decodedRun, verified, encoding, present, registrationEq, ordinal, callback, ?_⟩
  rcases branches with pinned | changed
  · exact Or.inl (guarded owner.prekeyScalar pinned)
  · exact Or.inr changed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionSplit.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionSplit.initialized
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionSplit
