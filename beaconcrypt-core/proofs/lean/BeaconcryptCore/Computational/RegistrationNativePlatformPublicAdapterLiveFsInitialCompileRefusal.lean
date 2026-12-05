-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileStartup
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRefusal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRuleNative
/-! The initial stop policy uses only the original public designation prefix and actual masked client. On the maintained actual roster it refuses the selected KEM handle only when the original policy already stops that read. -/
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

/-- The initial target stop is computed from the original public designation receipts and actual masked opening. -/
noncomputable def stopPolicy {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) : Policy n source :=
  fun transcript opening request => RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop created credential target
    (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix transcript) opening request

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Refusing the selected KEM handle preserves every actual read admitted by the original initial stop policy. -/
theorem read_client_refusal {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : Knowledge) (flag : Bool) (held : Linked configuration created credential before) :
    (simulateQ actualSide ((clientRead created credential (stopPolicy created credential target) (some target.2.val) request).run
      (view configuration created credential (before, flag)))).run (sideOf configuration created credential (before, flag)) =
    (simulateQ actualSide ((clientRead created credential (stopPolicy created credential target) none request).run
      (view configuration created credential (before, flag)))).run (sideOf configuration created credential (before, flag)) := by
  rw [client_read_run, client_read_run]
  congr 1
  rw [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.run_source,
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.run_source]
  simp only [sideOf, RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState]
  rw [RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual.get_side configuration created credential
    before.1.1.1.1.1.1 before.1.1.2.1 before.1.1.2.2]
  simp only [pure_bind]
  cases quiet : stopPolicy created credential target (view configuration created credential (before, flag)).transcript
      (RegistrationNativeKemServerState.project before.1.1.1.1.1.1.1) request with
  | true => simp only [ite_true]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [RegistrationNativePlatformPublicAdapterLiveFsClientStop.answer_unrefused created credential target
      (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix
        (view configuration created credential (before, flag)).transcript)
      before.1.1.1.1.1.1.1 held.2.1.1 request quiet]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Private receipt normalization preserves the actual selected-handle read refinement. -/
theorem read_projected_refusal {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : Knowledge) (flag : Bool) (held : Linked configuration created credential before) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.projectedSide
      configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
      ((clientRead created credential (stopPolicy created credential target) (some target.2.val) request).run
        (view configuration created credential (before, flag)))).run
      (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide (sideOf configuration created credential (before, flag))) =
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.projectedSide
      configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
      ((clientRead created credential (stopPolicy created credential target) none request).run
        (view configuration created credential (before, flag)))).run
      (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide (sideOf configuration created credential (before, flag))) := by
  have same := congrArg (Functor.map (Prod.map id RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide))
    (read_client_refusal configuration created credential target request before flag held)
  exact (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.side_program configuration created credential
    (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
    ((clientRead created credential (stopPolicy created credential target) (some target.2.val) request).run
      (view configuration created credential (before, flag))) (sideOf configuration created credential (before, flag))).symm.trans
    (same.trans (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.side_program configuration created credential
      (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
      ((clientRead created credential (stopPolicy created credential target) none request).run
        (view configuration created credential (before, flag))) (sideOf configuration created credential (before, flag))))

/-- The concrete initial stop policy supports the exact source read projection with the selected handle refused. -/
theorem read_query_target {budget : PqxdhDeploymentInterface.Budget}
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : State) (held : Linked configuration created credential before.1) :
    Prod.map id (viewSide configuration created credential) <$>
      (sourceHandler configuration created credential correct (stopPolicy created credential target) serverKid bounds bit (.inr request)).run before =
    (((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.projectedSide
      configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)).mapStateTBase
      (clientHandler created credential (stopPolicy created credential target) (some target.2.val) bit)).flattenStateT (.inr request)).run
        (viewSide configuration created credential before) := by
  apply (read_query_none configuration created credential correct (stopPolicy created credential target) serverKid bounds bit request before).trans
  simp only [viewSide, QueryImpl.flattenStateT_mapStateTBase_apply_run, clientHandler]
  exact congrArg (Functor.map (fun result => (result.1.1, result.1.2, result.2)))
      (read_projected_refusal configuration created credential target request before.1 before.2 held).symm

/-- All original initial/read queries share the exact observed indexed client projection. -/
theorem query_target {budget : PqxdhDeploymentInterface.Budget} (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (query : (Combined).Domain) (before : State) (held : Linked configuration created credential before.1) :
    Prod.map id (viewSide configuration created credential) <$>
      (sourceHandler configuration created credential correct (stopPolicy created credential target) serverKid bounds bit query).run before =
    (((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.projectedSide
      configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)).mapStateTBase
      (clientHandler created credential (stopPolicy created credential target) (some target.2.val) bit)).flattenStateT query).run
        (viewSide configuration created credential before) := by
  cases query with
  | inl query => cases query with
    | inl ordinary => exact ordinary_query configuration created credential correct (stopPolicy created credential target) (some target.2.val) serverKid bounds bit ordinary before
    | inr selected => cases selected with
      | build session left right =>
        exact challenge_query configuration created credential correct (stopPolicy created credential target) (some target.2.val) serverKid bounds bit session left right before
          (linked_capture configuration created credential before.1 held)
  | inr request => exact read_query_target configuration created credential correct target serverKid bounds bit request before held


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.stopPolicy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.stopPolicy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.read_client_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.read_client_refusal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.read_projected_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.read_projected_refusal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.read_query_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.read_query_target

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.query_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.query_target
