-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileRefusal
/-! Actual per-query initial callbacks lift to the full adaptive private indexed client under the invariant preserved by the original source execution. -/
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

/-- The complete adaptive source execution transports into the concrete initial client under its maintained local invariant. -/
theorem moves_projected_target {Value : Type} {budget : PqxdhDeploymentInterface.Budget} (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp Combined Value) (before : State) (held : Linked configuration created credential before.1) :
    Prod.map id (viewSide configuration created credential) <$>
      (simulateQ (sourceHandler configuration created credential correct (stopPolicy created credential target) serverKid bounds bit) work).run before =
    (simulateQ ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.projectedSide
      configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)).mapStateTBase
      (clientHandler created credential (stopPolicy created credential target) (some target.2.val) bit)).flattenStateT work).run
        (viewSide configuration created credential before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv' _ _
    (fun current => Linked configuration created credential current.1) (viewSide configuration created credential)
    (fun query current prior actual called => source_linked configuration created credential correct (stopPolicy created credential target) serverKid bounds bit query current prior actual called)
    (fun query current prior => query_target configuration created credential correct target serverKid bounds bit query current prior)
    work before held


/-- The original adaptive initial program runs in the actual observed indexed backend with only private receipts normalized. -/
theorem moves_in_target {Value : Type} {budget : PqxdhDeploymentInterface.Budget} (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp Combined Value) (before : State) (held : Linked configuration created credential before.1) :
    (fun result => ((result.1, view configuration created credential result.2),
      RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide
        (sideOf configuration created credential result.2))) <$>
      (simulateQ (sourceHandler configuration created credential correct (stopPolicy created credential target) serverKid bounds bit) work).run before =
    Prod.map id RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide <$>
      (simulateQ actualSide ((simulateQ (clientHandler created credential (stopPolicy created credential target) (some target.2.val) bit) work).run
        (view configuration created credential before))).run (sideOf configuration created credential before) := by
  have moved := congrArg (Functor.map (fun result => ((result.1, result.2.1), result.2.2)))
    (moves_projected_target configuration created credential correct target serverKid bounds bit work before held)
  have unflattened := OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT
    (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.projectedSide configuration created credential
      (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
    (clientHandler created credential (stopPolicy created credential target) (some target.2.val) bit) work (view configuration created credential before)
    (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide (sideOf configuration created credential before))
  have normalized := RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.side_program configuration created credential
    (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
    ((simulateQ (clientHandler created credential (stopPolicy created credential target) (some target.2.val) bit) work).run (view configuration created credential before))
    (sideOf configuration created credential before)
  simp only [viewSide, Functor.map_map, Prod.map_def, id_eq] at moved
  exact moved.trans (unflattened.symm.trans normalized.symm)

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
local notation "Packet" => {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng)}
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source


/-- The actual initialized stopped initial program moves into its concrete client with selection, roster and initialization laws discharged internally. -/
theorem initialized_moves {Value : Type} (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (bit : Bool)
    (work : OracleComp Combined Value) :
    (fun result => ((result.1, view configuration ready.initial.created ready.initial.credential result.2),
      RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide
        (sideOf configuration ready.initial.created ready.initial.credential result.2))) <$>
      (simulateQ (sourceHandler configuration ready.initial.created ready.initial.credential correct
        (stopPolicy ready.initial.created ready.initial.credential target) ready.initial.public.serverKeyId bounds bit) work).run
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start configuration objects ensureInit serverEd
          identityIndex identifier rng previous packet ready returned, false) =
    Prod.map id RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.side setup checks
        (RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation configuration ready.initial.created
          ready.initial.credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)))
        ((simulateQ (clientHandler ready.initial.created ready.initial.credential
          (stopPolicy ready.initial.created ready.initial.credential target) (some target.2.val) bit) work).run
          ClientState.initial)).run
        (sideOf configuration ready.initial.created ready.initial.credential
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start configuration objects ensureInit serverEd
            identityIndex identifier rng previous packet ready returned, false)) := by
  simpa only [initial_view configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned] using
    moves_in_target configuration ready.initial.created ready.initial.credential correct target ready.initial.public.serverKeyId bounds bit work
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start configuration objects ensureInit serverEd
        identityIndex identifier rng previous packet ready returned, false)
      (initial_linked configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.moves_projected_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.moves_projected_target

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.moves_in_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.moves_in_target

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.initialized_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.initialized_moves
