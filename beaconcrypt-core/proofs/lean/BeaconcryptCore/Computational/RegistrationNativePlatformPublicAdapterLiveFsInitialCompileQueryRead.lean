-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileQueryChallenge
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadClientSource
/-! The initial disclosure wrapper preserves the established actual optional-read law while retaining its own initial transcript and selection. -/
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

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations]
  [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto in
/-- Running the concrete initial wrapper retains every original lower read state and backend successor. -/
theorem client_read_run {S : Type}
    (implementation : QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)) (StateT S ProbComp))
    (policy : Policy n source) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : ClientState n source KemSK) (backend : S) :
    (simulateQ implementation ((clientRead created credential policy refused request).run before)).run backend =
      (fun result => ((result.1.1, { before with lower := result.1.2 }), result.2)) <$>
        (simulateQ implementation ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead created credential
          (fun _ opening asked => policy before.transcript opening asked) refused request).run before.lower)).run backend := by
  simp only [clientRead, StateT.run, bind_pure_comp, simulateQ_map]
  exact StateT.run_map (fun result : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK => (result.1, { before with lower := result.2 }))
    (simulateQ implementation ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead created credential
      (fun _ opening asked => policy before.transcript opening asked) refused request).run before.lower)) backend

/-- With no selected KEM handle refused, every optional disclosure reply has the exact source projection. -/
theorem read_projected_none (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : Knowledge) (flag : Bool) :
    (fun result => ((result.1, view configuration created credential result.2),
      RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide
        (sideOf configuration created credential result.2))) <$>
      (sourceHandler configuration created credential correct policy serverKid bounds bit (.inr request)).run (before, flag) =
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.projectedSide
      configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
      ((clientRead created credential policy none request).run (view configuration created credential (before, flag)))).run
      (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide
        (sideOf configuration created credential (before, flag))) := by
  rw [source_read_run, client_read_run]
  simp only [sideOf, RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState]
  rw [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.client_projected_source_none
    configuration created credential
    (fun _ opening asked => policy (view configuration created credential (before, flag)).transcript opening asked)
    request (view configuration created credential (before, flag)).lower before.1.1.1.1.1.1 before.1.1.2.1 before.1.1.2.2]
  by_cases stopped : policy before.1.2.1.initial.transcript
    (RegistrationNativePlatformPublicAdapterLiveFsServerView.opening configuration created credential before.1.1) request = true
  all_goals simp only [view, RegistrationNativePlatformPublicAdapterLiveFsServerView.opening] at stopped ⊢
  all_goals simp only [stopped, Bool.false_eq_true, ite_false, ite_true, map_pure]
  all_goals rfl

/-- The disclosure branch with no selected handle refused has the exact flattened per-query simulation used by the adaptive initial client. -/
theorem read_query_none (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : State) :
    Prod.map id (viewSide configuration created credential) <$>
      (sourceHandler configuration created credential correct policy serverKid bounds bit (.inr request)).run before =
    (((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.projectedSide
      configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)).mapStateTBase
      (clientHandler created credential policy none bit)).flattenStateT (.inr request)).run
        (viewSide configuration created credential before) := by
  simpa only [viewSide, QueryImpl.flattenStateT_mapStateTBase_apply_run, clientHandler,
    Functor.map_map, Prod.map_def, id_eq] using
    congrArg (Functor.map (fun result => (result.1.1, result.1.2, result.2)))
      (read_projected_none configuration created credential correct policy serverKid bounds bit request before.1 before.2)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_read_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_read_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.read_projected_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.read_projected_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.read_query_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.read_query_none
