-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighServerOrigins
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighAssociationExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution
/-! Actual cold high executions derive historical authenticated-root association internally. Private public-fact receipts preserve this same maintained association beside the exact source tape and current objects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOriginsExecution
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


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual cold constructor has no earlier authentication entry; its empty association follows internally along with real source token coverage. -/
theorem cold (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighServerOrigins.Invariant configuration ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) := by
  refine ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighAssociationExecution.cold
    configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned, ?_, ?_⟩
  · intro identifier origin selected
    change none = some origin at selected
    cases selected
  · exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInitialization.world setup configuration.generator configuration.view
      configuration.views objects ensureInit serverEd configuration.mlGeneration configuration.edGetter configuration.mlGetter
        previous identityIndex identifier rng packet ready returned

/-- Every initialized full adaptive high execution retains its actual historical source authentication/root occurrence after the token moves or disappears. -/
theorem initialized (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.Spec (source := source) (KemSK := KemSK)) A)
    (result : A × RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.handler configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds bit) work).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.start
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned))) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighServerOrigins.Invariant configuration ready.initial.created ready.initial.credential result.2 :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighServerOrigins.program configuration ready.initial.created ready.initial.credential correct
    ready.initial.public.serverKeyId bounds bit work
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) result
      (cold configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) supported

/-- Adding actual public knowledge receipts retains the same cold-derived historical root association and authentication chronology. -/
theorem initialized_knowledge (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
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
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned))) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighServerOrigins.Invariant configuration ready.initial.created ready.initial.credential result.2.1 := by
  apply initialized configuration objects ensureInit serverEd identityIndex identifier rng correct previous packet ready returned
    bounds bit work (result.1, result.2.1)
  have erased := RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.program_erase configuration ready.initial.created ready.initial.credential
    correct ready.initial.public.serverKeyId bounds bit work
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start] at erased
  rw [← erased, support_map]
  exact Set.mem_image_of_mem _ supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOriginsExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOriginsExecution.cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOriginsExecution.cold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOriginsExecution.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOriginsExecution.initialized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOriginsExecution.initialized_knowledge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOriginsExecution.initialized_knowledge
