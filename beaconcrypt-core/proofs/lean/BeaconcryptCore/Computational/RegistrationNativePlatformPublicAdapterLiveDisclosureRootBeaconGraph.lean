-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOriginsExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph
/-! Actual initialized Beacon kernels supply their literal births, original source root occurrences and finite source-generated graph recipes for either direction at every finite logical position. The private original input is never substituted for a cleared live getter. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconGraph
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



/-- Every actual initialized current Beacon kernel supplies its original source root occurrence and complete directional positions at arbitrary finite logical position (wire sequence position plus one). -/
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
    (owner : Nat) (kernel : ratchet.concrete.ConcreteRatchetKernel)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel configuration.views (.beacon owner)
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration ready.initial.created ready.initial.credential result.2.1.1.1)) = some kernel)
    (outgoing : Bool) (position : Nat) :
    ∃ origin hit, ∃ raw : Slice U8,
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan result.2.1.1.1.2
        RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots (.beacon owner) = some origin ∧
      (∃ initial completed, origin.birth = .beacon initial completed) ∧
      RawCtxPositionedOwner.Positioned setup.source.crypto
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins setup.source origin.birth).1
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins setup.source origin.birth).2 kernel ∧
      hit ∈ result.2.1.1.2.2.roots ∧ hit.sourceOrdinal = origin.callback ∧
      hit.callback = some (.inl (.inr (.finish owner raw))) ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.rootValue setup.source.crypto ⟨hit.request.input⟩ = origin.birth.root ∧
      (⟨0, RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.wholeInput setup.source.crypto ⟨hit.request.input⟩⟩ :
        RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.Timed
          (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Rule source KemSK)) ∈
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.rules configuration ready.initial.created ready.initial.credential result.2
          (RawCtxSourceLineagePositions.inputAt
            (if outgoing then .initialSecond (.root origin.birth.root) else .initialFirst (.root origin.birth.root)) position) ∧
      (⟨0, RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.components setup.source.crypto ⟨hit.request.input⟩⟩ :
        RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.Timed
          (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Rule source KemSK)) ∈
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.rules configuration ready.initial.created ready.initial.credential result.2
          (RawCtxSourceLineagePositions.inputAt
            (if outgoing then .initialSecond (.root origin.birth.root) else .initialFirst (.root origin.birth.root)) position) := by
  have maintained := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOriginsExecution.initialized_knowledge
    configuration objects ensureInit serverEd identityIndex identifier rng correct previous packet ready returned bounds bit work result supported
  obtain ⟨origin, recorded, kind, linked, positioned⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOrigins.lookup configuration ready.initial.created ready.initial.credential
      result.2.1.1 maintained owner kernel selected
  obtain ⟨agreed, birth, receipt, root, reached, ordinal, raw, command⟩ := linked
  have original := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconReceipt.root_value (setup := setup) agreed birth receipt
  have generated := RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.root_present setup ready.initial.created
    result.2.1.1.2.2.roots receipt.root reached
      (RawCtxSourceLineagePositions.inputAt
        (if outgoing then .initialSecond (.root origin.birth.root) else .initialFirst (.root origin.birth.root)) position)
  exact ⟨origin, receipt.root, raw, recorded, kind, positioned, reached, ordinal, command,
    original.trans root.symm, List.mem_append_left _ generated.1, List.mem_append_left _ generated.2⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconGraph

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconGraph.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconGraph.initialized
