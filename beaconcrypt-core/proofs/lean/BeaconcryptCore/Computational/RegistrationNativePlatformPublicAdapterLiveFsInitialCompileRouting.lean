-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileClient
/-! The literal initial template routes through the same actual observed indexed root and private KEM services as the accepted live hybrids, preserving its full final decision. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations]
variable {n :Nat} {KemSK P R A :Type}
variable {I E Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)

variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source)
local notation "Knowledge" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.State (n := n) configuration created credential

local notation "High" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential
local notation "State" => Knowledge × Bool
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)


local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential
local notation "Receipts" => List (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.Receipt source KemSK)

local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation
  (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
local notation "actualSide" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.side setup checks rootImplementation

local notation "RootState" => RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend
  (n := n) (source := source) (P := P) (KemSK := KemSK) × RegistrationNativePlatformPublicAdapterArchivalRootService.State
local notation "Collector" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace RootState
local notation "ambient" => RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential

/-- The compiled initial client runs in the unchanged actual routed private KEM and root implementation. -/
noncomputable def liveReal {Value : Type}
    (budget : PqxdhDeploymentInterface.Budget) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) (guess : Value → Bool) (bit : Bool) (work : OracleComp Combined Value) (start : RootState) : ProbComp Bool :=
  Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedRouting.implementation setup ambient
    (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
    (liveProgram setup checks budget target winning guess bit created credential work)).run
      (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.project start)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The exact initial observed template transports its decision through the existing actual private-KEM route. -/
theorem template_real {Value : Type}
    (budget : PqxdhDeploymentInterface.Budget) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) (guess : Value → Bool) (bit : Bool) (work : OracleComp Combined Value) (before : RootState × Collector) :
    Prod.fst <$> (simulateQ actualSide (liveTemplate setup.source budget target winning guess bit created credential work)).run before =
      liveReal configuration created credential budget target winning guess bit work before.1 :=
  root_side_program configuration created credential target.1.val _ before

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
local notation "Packet" => {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng)}
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source


local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

/-- The actual initialized stopped decision is exactly the unchanged routed initial private-KEM client decision. -/
theorem stopped_real {Value : Type} (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) (guess : Value → Bool) (bit : Bool) (work : OracleComp Combined Value) :
    (fun result => clientDecision setup.source canonical budget target winning guess bit result.1
      (view configuration ready.initial.created ready.initial.credential result.2)) <$>
      (simulateQ (sourceHandler configuration ready.initial.created ready.initial.credential correct
        (stopPolicy ready.initial.created ready.initial.credential target) ready.initial.public.serverKeyId bounds bit) work).run
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start configuration objects ensureInit serverEd
          identityIndex identifier rng previous packet ready returned, false) =
    liveReal configuration ready.initial.created ready.initial.credential budget target winning guess bit work
      (sideOf configuration ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start configuration objects ensureInit serverEd
          identityIndex identifier rng previous packet ready returned, false)).1 :=
  (stopped_client configuration objects ensureInit serverEd identityIndex identifier rng previous correct packet ready returned
    bounds budget target winning guess bit work).trans
    (template_real configuration ready.initial.created ready.initial.credential budget target winning guess bit work
      (sideOf configuration ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start configuration objects ensureInit serverEd
          identityIndex identifier rng previous packet ready returned, false)))

/-- At each supported actual constructor packet the original physical initial event has exactly the routed client probability. -/
theorem physical_real {Value : Type} (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) (guess : Value → Bool) (bit : Bool) (work : OracleComp Combined Value) :
    𝒟[(sourceEvent setup.source canonical budget target winning guess bit) <$>
      RegistrationNativePlatformPublicAdapterSourceRuntime.run
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.interpreter configuration ready.initial.created bit) work)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.initial packet.val.2 ready previous)] {true} =
    𝒟[liveReal configuration ready.initial.created ready.initial.credential budget target winning guess bit work
      (sideOf configuration ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start configuration objects ensureInit serverEd
          identityIndex identifier rng previous packet ready returned, false)).1] {true} := by
  have source := RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialized_physical configuration objects ensureInit serverEd
    identityIndex identifier rng previous correct packet ready returned bounds bit work
  rw [← QueryImpl.simulateQ_compose] at source
  have source' : (fun result => RegistrationNativePlatformPublicAdapterSourceRuntime.embed
      (result.1, physical configuration ready.initial.created ready.initial.credential result.2)) <$>
      (simulateQ (originalHandler configuration ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds bit) work).run
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start configuration objects ensureInit serverEd
          identityIndex identifier rng previous packet ready returned) =
      RegistrationNativePlatformPublicAdapterSourceRuntime.run
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.interpreter configuration ready.initial.created bit) work)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.initial packet.val.2 ready previous) := source
  rw [← source', Functor.map_map]
  have stopped := stop_event_run configuration ready.initial.created ready.initial.credential correct budget target winning guess bit
    ready.initial.public.serverKeyId bounds work
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start configuration objects ensureInit serverEd
      identityIndex identifier rng previous packet ready returned)
    (initial_ghost_inv configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned target)
  rw [stopped_real configuration objects ensureInit serverEd identityIndex identifier rng previous correct packet ready returned
    bounds budget target winning guess bit work] at stopped
  exact stopped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.liveReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.liveReal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.template_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.template_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.stopped_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.stopped_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.physical_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.physical_real
