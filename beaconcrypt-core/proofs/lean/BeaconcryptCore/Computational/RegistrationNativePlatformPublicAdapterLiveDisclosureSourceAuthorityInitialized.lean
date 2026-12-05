-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityTarget
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceHonestRecipient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceInitialTarget
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentityExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthExecution
/-! The literal initialized challenge assigns its actual frozen root/authentication target and every matching source authority internally from the unchanged broad public event. Actual raw acceptance, the historical source token, honest publication and the retained owner all come from the same complete execution; no caller authority list, packet interpretation or successful Build/Finish premise is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityInitialized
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
      (target : RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.Target source)
      (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (decoded : registration.InitPacket),
      result.2.1.2.2 = some frozen ∧
      (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.scan frozen.2
        RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty).tokens dispatch.session = some authentication ∧
      frozen.1.1.1.1.beacons[index]? = some owner ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Linked (setup := setup) result.2.1.1.2.2 dispatch.session authentication ∧
      target = RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.initial setup ready.initial.created ready.initial.credential
        frozen.1.1.1.1 authentication ∧
      RegistrationNativeWire.readInit wire (TranscriptAuthParts.absSlice authentication.packet) = some decoded ∧
      owner.identitySeed ∈ target.edAuthorities ∧
      (∀ secret, secret ∈ target.mlAuthorities ↔ False) ∧
      target.input = RawCtxSourceChainHandles.Chain.initialFirst (.root authentication.registration.agreement.root) ∧
      target.authenticated = authentication.callback := by
  obtain ⟨frozen, accepted, keys, index, owner, stored, found, receipted, _verified, _published, encoding⟩ :=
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
  obtain ⟨decoded, decodedRun, edMember, mlComplete⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityTarget.at_accept
    setup ready.initial.created ready.initial.credential frozen.1.1.1.1 authentication owner (List.mem_of_getElem? found)
      good raw sameRaw accepted candidate encoding
  obtain ⟨token, _accepted, _keys, _index, present, _receipt, _verified, _created, _published⟩ := eligible
  obtain ⟨rootFrozen, rootAuthentication, target, rootStored, _objects, rootRecorded, _registration, linked, targetEq, _input, _time⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureSourceInitialTarget.initialized configuration objects ensureInit serverEd
      identityIndex identifier rng correct previous packet ready returned bounds bit work result supported dispatch selected token present
  have rootFrozenEq : rootFrozen = frozen := Option.some.inj (rootStored.symm.trans stored)
  subst rootFrozen
  have sameAuthentication : rootAuthentication = authentication := Option.some.inj (rootRecorded.symm.trans recorded)
  subst rootAuthentication
  have descriptor := RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.initial_descriptor setup ready.initial.created ready.initial.credential
    frozen.1.1.1.1 authentication
  refine ⟨frozen, authentication, target, index, owner, decoded, stored, recorded, found, linked, targetEq, decodedRun, ?_, ?_, ?_, ?_⟩
  · rw [targetEq]
    exact edMember
  · rw [targetEq]
    exact mlComplete
  · rw [targetEq]
    exact descriptor.1
  · rw [targetEq]
    exact descriptor.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityInitialized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityInitialized.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityInitialized.initialized
