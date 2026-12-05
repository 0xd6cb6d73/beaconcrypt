-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph
/-! The actual initialized high execution constructs its initial-record freshness target from the frozen token, exact authentication occurrence and complete matching source signing-credential inventory. This descriptor is private analysis data and preserves the original broad public eligibility; no caller authority list or successful publication is required. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceInitialTarget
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
    ∃ frozen authentication target,
      result.2.1.2.2 = some frozen ∧
      dispatch.before = RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceObjects configuration ready.initial.created ready.initial.credential frozen ∧
      (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.scan frozen.2
        RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty).tokens dispatch.session = some authentication ∧
      authentication.registration = token.registration ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Linked (setup := setup) result.2.1.1.2.2 dispatch.session authentication ∧
      target = RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.initial setup ready.initial.created ready.initial.credential
        frozen.1.1.1.1 authentication ∧
      target.input = RawCtxSourceChainHandles.Chain.initialFirst (.root token.registration.agreement.root) ∧
      target.authenticated = authentication.callback := by
  have maintained := RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozenExecution.initialized_knowledge
    configuration objects ensureInit serverEd identityIndex identifier rng correct previous packet ready returned bounds bit work result supported
  obtain ⟨frozen, authentication, stored, same, recorded, equal, linked⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozenInvariant.lookup_auth configuration ready.initial.created ready.initial.credential
      result.2.1 maintained dispatch selected token present
  have descriptor := RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.initial_descriptor setup ready.initial.created ready.initial.credential
    frozen.1.1.1.1 authentication
  have rootEq := congrArg (fun registration : peer.ConsumedRegistration => registration.agreement.root) equal
  exact ⟨frozen, authentication, _, stored, same, recorded, equal, linked, rfl,
    by simpa only [rootEq] using descriptor.1, descriptor.2⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceInitialTarget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceInitialTarget.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceInitialTarget.initialized
