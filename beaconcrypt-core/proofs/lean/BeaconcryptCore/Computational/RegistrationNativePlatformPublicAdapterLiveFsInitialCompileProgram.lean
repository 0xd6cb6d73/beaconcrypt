-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileInvariant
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

/-- All original initial/read queries share the exact observed indexed client projection. -/
theorem query_none (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (query : (Combined).Domain) (before : State) (held : Linked configuration created credential before.1) :
    Prod.map id (viewSide configuration created credential) <$>
      (sourceHandler configuration created credential correct policy serverKid bounds bit query).run before =
    (((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.projectedSide
      configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)).mapStateTBase
      (clientHandler created credential policy none bit)).flattenStateT query).run
        (viewSide configuration created credential before) := by
  cases query with
  | inl query => cases query with
    | inl ordinary => exact ordinary_query configuration created credential correct policy none serverKid bounds bit ordinary before
    | inr selected => cases selected with
      | build session left right =>
        exact challenge_query configuration created credential correct policy none serverKid bounds bit session left right before
          (linked_capture configuration created credential before.1 held)
  | inr request => exact read_query_none configuration created credential correct policy serverKid bounds bit request before

/-- The complete adaptive source execution transports into the concrete initial client under its maintained local invariant. -/
theorem moves_projected_none {Value : Type} (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp Combined Value) (before : State) (held : Linked configuration created credential before.1) :
    Prod.map id (viewSide configuration created credential) <$>
      (simulateQ (sourceHandler configuration created credential correct policy serverKid bounds bit) work).run before =
    (simulateQ ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.projectedSide
      configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)).mapStateTBase
      (clientHandler created credential policy none bit)).flattenStateT work).run
        (viewSide configuration created credential before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv' _ _
    (fun current => Linked configuration created credential current.1) (viewSide configuration created credential)
    (fun query current prior actual called => source_linked configuration created credential correct policy serverKid bounds bit query current prior actual called)
    (fun query current prior => query_none configuration created credential correct policy serverKid bounds bit query current prior)
    work before held

/-- The original adaptive initial program runs in the actual observed indexed backend with only private receipts normalized. -/
theorem moves_in_none {Value : Type} (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp Combined Value) (before : State) (held : Linked configuration created credential before.1) :
    (fun result => ((result.1, view configuration created credential result.2),
      RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide
        (sideOf configuration created credential result.2))) <$>
      (simulateQ (sourceHandler configuration created credential correct policy serverKid bounds bit) work).run before =
    Prod.map id RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide <$>
      (simulateQ actualSide ((simulateQ (clientHandler created credential policy none bit) work).run
        (view configuration created credential before))).run (sideOf configuration created credential before) := by
  have moved := congrArg (Functor.map (fun result => ((result.1, result.2.1), result.2.2)))
    (moves_projected_none configuration created credential correct policy serverKid bounds bit work before held)
  have unflattened := OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT
    (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.projectedSide configuration created credential
      (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
    (clientHandler created credential policy none bit) work (view configuration created credential before)
    (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide (sideOf configuration created credential before))
  have normalized := RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.side_program configuration created credential
    (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
    ((simulateQ (clientHandler created credential policy none bit) work).run (view configuration created credential before))
    (sideOf configuration created credential before)
  simp only [viewSide, Functor.map_map, Prod.map_def, id_eq] at moved
  exact moved.trans (unflattened.symm.trans normalized.symm)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.query_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.query_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.moves_projected_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.moves_projected_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.moves_in_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.moves_in_none
