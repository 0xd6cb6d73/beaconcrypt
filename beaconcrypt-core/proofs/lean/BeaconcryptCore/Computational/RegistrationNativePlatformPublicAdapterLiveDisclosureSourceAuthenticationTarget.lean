-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceInitialTarget
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthenticationExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph
/-! The actual frozen initial challenge carries the exact raw decoded authentication packet. Beacon Init has no ML verification key; the retained Server ML authentication belongs to the response path. This follows from the same initialized chronological source execution and original token receipt, without restricting the broad public challenge event or requiring successful Build or Finish. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthenticationTarget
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
    (token : beaconcrypt_public_wrapper.server.RegistrationOutput)
    (present : dispatch.before.tokens dispatch.session = some token) :
    ∃ frozen authentication decoded,
      result.2.1.2.2 = some frozen ∧
      dispatch.before = RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceObjects configuration ready.initial.created ready.initial.credential frozen ∧
      (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.scan frozen.2
        RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty).tokens dispatch.session = some authentication ∧
      authentication.registration = token.registration ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Linked (setup := setup) result.2.1.1.2.2 dispatch.session authentication ∧
      RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice authentication.packet) = some decoded ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.packetMl authentication = none := by
  obtain ⟨frozen, authentication, _target, stored, same, recorded, equal, linked, _targetEq, _input, _authenticated⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureSourceInitialTarget.initialized configuration objects ensureInit serverEd
      identityIndex identifier rng correct previous packet ready returned bounds bit work result supported dispatch selected token present
  have maintained := RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthenticationExecution.initialized
    configuration objects ensureInit serverEd identityIndex identifier rng correct previous packet ready returned bounds bit work result supported
  have frozenParsed := maintained.2 frozen stored
  obtain ⟨decoded, decodedRun⟩ := frozenParsed dispatch.session authentication recorded
  exact ⟨frozen, authentication, decoded, stored, same, recorded, equal, linked, decodedRun, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthenticationTarget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthenticationTarget.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthenticationTarget.initialized
