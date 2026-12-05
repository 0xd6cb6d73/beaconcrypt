-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOriginsExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph
/-! Every initialized current Server stream obtains its original root recipe and both directional positions from the same actual high execution. Every finite positive record position then uses the internally generated graph at that actual birth; no root inverse, assumed DAG, postkernel equation or successful selected operation is required. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerGraph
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


/-- Every actual initialized Server kernel supplies its original root occurrence and full positions for either direction at every finite logical position (wire sequence position + 1). -/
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
    (peerId : U64) (kernel : ratchet.concrete.ConcreteRatchetKernel)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel configuration.views (.serverPeer peerId)
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration ready.initial.created ready.initial.credential result.2.1.1.1)) = some kernel)
    (outgoing : Bool) (position : Nat) :
    ∃ origin, ∃ handle : Nat, ∃ authentication : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.Receipt, ∃ hit,
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan result.2.1.1.1.2
        RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots (.serverPeer peerId) = some origin ∧
      (∃ initial hashed, origin.birth = .server initial hashed) ∧
      RawCtxPositionedOwner.Positioned setup.source.crypto
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins setup.source origin.birth).1
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins setup.source origin.birth).2 kernel ∧
      hit ∈ result.2.1.1.2.2.roots ∧
      hit.sourceOrdinal = authentication.callback ∧
      hit.callback = some (.inl (.inr (.accept authentication.packet))) ∧
      origin.birth.root = authentication.registration.agreement.root ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.rootValue setup.source.crypto ⟨hit.request.input⟩ = origin.birth.root ∧
      (⟨0, RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.wholeInput setup.source.crypto ⟨hit.request.input⟩⟩ :
        RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.Timed
          (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Rule source KemSK)) ∈
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.rules configuration ready.initial.created ready.initial.credential result.2
          (RawCtxSourceLineagePositions.inputAt
            (if outgoing then .initialFirst (.root origin.birth.root) else .initialSecond (.root origin.birth.root)) position) ∧
      (⟨0, RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.components setup.source.crypto ⟨hit.request.input⟩⟩ :
        RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.Timed
          (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Rule source KemSK)) ∈
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.rules configuration ready.initial.created ready.initial.credential result.2
          (RawCtxSourceLineagePositions.inputAt
            (if outgoing then .initialFirst (.root origin.birth.root) else .initialSecond (.root origin.birth.root)) position) ∧
      ∃ opening : RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.RootState
        (n := n) (source := source) (P := P) (KemSK := KemSK),
        hit.callbackStart = some opening ∧ handle = opening.1.1.1.server.sessions.length := by
  have maintained := RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOriginsExecution.initialized_knowledge
    configuration objects ensureInit serverEd identityIndex identifier rng correct previous packet ready returned bounds bit work result supported
  obtain ⟨origin, handle, authentication, recorded, kind, root, linked, positioned⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOrigins.lookup configuration ready.initial.created ready.initial.credential
      result.2.1.1 maintained peerId kernel selected
  obtain ⟨accepted, birth, receipt, reached, matched, ordinal, command, frontier⟩ := linked
  have original := RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.receipt_root (setup := setup) accepted birth receipt
  have rootEq : accepted.root = origin.birth.root :=
    (congrArg (fun registration : peer.ConsumedRegistration => registration.agreement.root) matched).symm.trans root.symm
  have generated := RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.root_present setup ready.initial.created
    result.2.1.1.2.2.roots receipt.root reached
      (RawCtxSourceLineagePositions.inputAt
        (if outgoing then .initialFirst (.root origin.birth.root) else .initialSecond (.root origin.birth.root)) position)
  exact ⟨origin, handle, authentication, receipt.root, recorded, kind, positioned, reached, ordinal.symm, command,
    root, original.trans rootEq, List.mem_append_left _ generated.1, List.mem_append_left _ generated.2, frontier⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerGraph

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerGraph.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerGraph.initialized
