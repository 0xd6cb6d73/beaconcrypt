-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityTarget
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityInitialized
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceHonestRecipient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceInitialTarget
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentityExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionExecution
/-! Unchanged broad initial eligibility names the actual historical authentication and its original preclear root request. The initialized source guard is joined to that same receipt. Required public-prekey correspondence is stated as the remaining implication, so no root/input inversion or strengthened eligibility is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTarget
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
      ∀ scalar,
        (PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate decoded)).map
          (fun keys => keys.2.prekey) = some (setup.dh.publicKey scalar) →
        RegistrationNativeRelatedFamily.Protected (setup.joint.staticDh ready.initial.created.seed (setup.dh.publicKey scalar))
          (PqxdhRefinement.absBytes receipt.root.request.input) := by
  obtain ⟨frozen, candidateInput, keys, index, owner, stored, found, receipted, verified, _published, encoding⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureSourceHonestRecipient.initialized configuration objects ensureInit serverEd
      identityIndex identifier rng correct previous packet ready returned bounds bit work result supported dispatch selected eligible
  obtain ⟨raw, rawSelected, candidate⟩ := Option.bind_eq_some_iff.mp receipted
  have acceptedHistory := RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthExecution.initialized
    configuration objects ensureInit serverEd identityIndex identifier rng correct previous packet ready returned bounds bit work result supported
  obtain ⟨authFrozen, authStored, matched⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen.lookup
    configuration ready.initial.created ready.initial.credential result.2.1 acceptedHistory dispatch selected raw rawSelected
  have sameFrozen : authFrozen = frozen := Option.some.inj (authStored.symm.trans stored)
  subst authFrozen
  obtain ⟨authentication, recorded, sameRaw⟩ := matched
  have identities := RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentityExecution.initialized
    configuration objects ensureInit serverEd identityIndex identifier rng correct previous packet ready returned bounds bit work result supported
  have good := identities.2 frozen stored dispatch.session authentication recorded
  obtain ⟨decoded, decodedRun, _edMember, _mlComplete⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityTarget.at_accept
    setup ready.initial.created ready.initial.credential frozen.1.1.1.1 authentication owner (List.mem_of_getElem? found)
      good raw sameRaw candidateInput candidate encoding
  obtain ⟨token, _accepted, _keys, _index, present, _receipt, _verified, _created, _published⟩ := eligible
  obtain ⟨rootFrozen, rootAuthentication, target, rootStored, _objects, rootRecorded, _registration, linked, targetEq, _input, _time⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureSourceInitialTarget.initialized configuration objects ensureInit serverEd
      identityIndex identifier rng correct previous packet ready returned bounds bit work result supported dispatch selected token present
  have rootFrozenEq : rootFrozen = frozen := Option.some.inj (rootStored.symm.trans stored)
  subst rootFrozen
  have sameAuthentication : rootAuthentication = authentication := Option.some.inj (rootRecorded.symm.trans recorded)
  subst rootAuthentication
  have rawDecoded : RegistrationNativeWire.readInit canonical (TranscriptAuthParts.absSlice authentication.packet) = some decoded := by
    simpa only [RegistrationNativeWire.readInit, RegistrationNativePlatformOrdinaryExperiment.canonicalWire] using decodedRun
  have candidateFound : PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec canonical)
      (TranscriptAuthParts.absSlice authentication.packet) = some candidateInput := by
    rw [sameRaw]
    exact candidate
  have candidateEq : RegistrationRootInput.candidate decoded = candidateInput :=
    Option.some.inj ((RegistrationNativeKemPublicTarget.candidate_read canonical
      (TranscriptAuthParts.absSlice authentication.packet) decoded rawDecoded).symm.trans candidateFound)
  obtain ⟨serverAccepted, birth, receipt, present, registrationEq, ordinal, callback, _opening⟩ := linked
  have maintained := RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionExecution.initialized
    configuration objects ensureInit serverEd identityIndex identifier rng correct previous packet ready returned bounds bit work result supported
  refine ⟨frozen, authentication, index, owner, decoded, keys, serverAccepted, birth, receipt, stored, recorded, found,
    decodedRun, ?_, ?_, present, registrationEq, ordinal, callback, ?_⟩
  · rw [candidateEq]
    exact verified
  · rw [candidateEq]
    exact encoding
  · intro scalar publicPrekey
    exact RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInvariant.lookup
      ready.initial.created result.2.1.1.2.2 maintained receipt.root present authentication.packet decoded scalar callback decodedRun publicPrekey

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTarget.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTarget.initialized
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTarget
