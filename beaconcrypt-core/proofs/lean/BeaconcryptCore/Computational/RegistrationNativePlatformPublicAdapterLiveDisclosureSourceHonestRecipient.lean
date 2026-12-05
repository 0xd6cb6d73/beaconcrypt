-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicDesignation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph
/-! The unchanged broad public initial challenge event identifies an actual retained honest owner identity in its exact pre-Build frozen source state. Both public-receipt inclusion and the valid source audit are derived internally from the same complete initialized execution, including legacy analysis and later disclosures. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceHonestRecipient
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

theorem initialized (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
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
    ∃ frozen accepted keys index owner,
      result.2.1.2.2 = some frozen ∧ frozen.1.1.1.1.beacons[index]? = some owner ∧
      (PqxdhDeploymentTranscript.acceptOf
        (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix dispatch.publicBefore) dispatch.session).bind
          (PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec canonical)) = some accepted ∧
      PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto accepted = some keys ∧
      PqxdhDeploymentTranscript.Publishes (RegistrationNativeWire.ledgerCodec canonical)
        (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix dispatch.publicBefore) accepted keys.2.pqKey index ∧
      accepted.identityKey = PqxdhEd25519EufCma.encodedIdentity (setup.joint.publicKeys owner.identitySeed).ed25519 := by
  have receipts := RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationExecution.initialized
    configuration objects ensureInit serverEd identityIndex identifier rng correct previous packet ready returned bounds bit work result supported
  obtain ⟨frozen, stored, included⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationFrozen.lookup
    configuration ready.initial.created ready.initial.credential _ receipts dispatch selected
  have paths := RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditExecution.initialized
    configuration objects ensureInit serverEd identityIndex identifier rng correct previous packet ready returned bounds bit work result supported
  have valid := paths.2 frozen stored
  obtain ⟨_token, accepted, keys, index, _present, receipted, verified, _created, published⟩ := eligible
  obtain ⟨owner, found, identity⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicDesignation.publishes_identity
    configuration ready.initial.created ready.initial.credential frozen.1.1 valid dispatch.publicBefore included accepted keys.2.pqKey index published
  exact ⟨frozen, accepted, keys, index, owner, stored, found, receipted, verified, published, identity⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceHonestRecipient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceHonestRecipient.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceHonestRecipient.initialized
