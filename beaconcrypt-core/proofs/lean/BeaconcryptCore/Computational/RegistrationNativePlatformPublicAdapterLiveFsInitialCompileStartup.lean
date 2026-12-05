-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileProgram
/-! The actual physical constructor establishes the initial compiler invariant and executable initial client state directly. -/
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

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
local notation "Packet" => {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng)}
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The supported physical constructor establishes selection linkage and actual owner handles internally. -/
theorem initial_linked (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready) :
    Linked configuration ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) := by
  refine ⟨Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
  · exact RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.startup_handles configuration objects ensureInit serverEd
      identityIndex identifier rng previous packet ready returned
  · intro frozen found
    cases found

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The same physical constructor supplies the executable initial client's literal empty private state. -/
theorem initial_view (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready) :
    view configuration ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned, false) =
      ClientState.initial (n := n) (source := source) (KemSK := KemSK) := rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The same initial client side contains the actual native/platform state with empty Book and collector. -/
theorem initial_side (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready) :
    sideOf configuration ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned, false) =
      ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project (ready.initial.state, previous),
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.emptyBook), {}) := rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual constructor's empty private pool receipts are unchanged by normalization. -/
theorem initial_normalized (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready) :
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide
      (sideOf configuration ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start
          configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned, false)) =
    sideOf configuration ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned, false) := by
  rw [initial_side configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned]
  have empty_pool := (RegistrationNativePlatformPublicAdapterInitializationPhysical.ready_shape setup configuration.generator
    configuration.view previous identityIndex identifier rng packet.val ready packet.property returned).2.1
  simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide,
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeRoot,
    RegistrationNativePlatformPublicAdapterLiveFsKemSource.normalize,
    RegistrationNativePlatformPublicAdapterArchivalKemNative.project, empty_pool]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.initial_linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.initial_linked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.initial_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.initial_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.initial_side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.initial_side

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.initial_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.initial_normalized
