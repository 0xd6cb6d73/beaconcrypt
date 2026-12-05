-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthenticationHigh
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution
/-! The literal initialized source/root/knowledge execution retains actual parsing of every historical accepted packet in both its current and frozen Base. The original cold packet supplies initialization, and the exact two instrumentation-erasure laws supply all supported source calls internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthenticationExecution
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




section Generic
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)

/-- The complete same root/knowledge execution internally maintains the actual current and frozen accepted-packet parsing. -/
theorem program (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.Spec (source := source) (KemSK := KemSK)) A)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.State (n := n) configuration created credential)
    (result : A × RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.State (n := n) configuration created credential)
    (prior : RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthenticationHigh.Invariant configuration created credential
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.erase configuration created credential before.1))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.handler
      configuration created credential correct serverKid bounds bit) work).run before)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthenticationHigh.Invariant configuration created credential
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.erase configuration created credential result.2.1) := by
  have rootResult : (result.1, result.2.1) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.handler configuration created credential correct serverKid bounds bit) work).run before.1) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.program_erase configuration created credential correct
      serverKid bounds bit work before, support_map]
    exact Set.mem_image_of_mem _ supported
  have sourceResult : (result.1, RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.erase configuration created credential result.2.1) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.handler configuration created credential serverKid bounds bit) work).run
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.erase configuration created credential before.1)) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.program_erase configuration created credential correct
      serverKid bounds bit work before.1, support_map]
    exact Set.mem_image_of_mem _ rootResult
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthenticationHigh.program configuration created credential serverKid bounds bit work
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.erase configuration created credential before.1) _ prior sourceResult
end Generic
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)



omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The same literal cold constructor initializes an empty historical authentication table and no frozen challenge state; no caller audit or empty-history assumption is supplied. -/
theorem cold (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthenticationHigh.Invariant configuration ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.erase configuration ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start configuration objects ensureInit serverEd
          identityIndex identifier rng previous packet ready returned).1) := by
  constructor
  · exact RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthentication.empty_parsed
  · intro frozen stored
    cases stored

/-- Every complete actual initialized high source/root/knowledge run internally retains accepted-packet parsing for both current and frozen native/platform states. -/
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
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned))) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthenticationHigh.Invariant configuration ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.erase configuration ready.initial.created ready.initial.credential result.2.1) :=
  program configuration ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds bit work _ result
    (cold configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthenticationExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthenticationExecution.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthenticationExecution.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthenticationExecution.cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthenticationExecution.cold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthenticationExecution.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthenticationExecution.initialized
