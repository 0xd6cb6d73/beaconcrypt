-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileGhost
/-! Original public initial callbacks only extend their public transcript, preserve successful read observations and retain the frozen pre-Build prefix of every selected challenge. -/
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

/-- Every selected dispatch retains a prefix of the current original public initial transcript. -/
def SelectedPrefix (before : Knowledge) : Prop :=
  ∀ dispatch, before.1.2.1.initial.selected = some dispatch → dispatch.publicBefore <+: before.1.2.1.initial.transcript

/-- Actual ordinary public callbacks preserve the selected prefix and successful observations while extending the public transcript. -/
theorem ordinary_metadata (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : State) (prior : SelectedPrefix configuration created credential before.1)
    (result : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Range query × State)
    (called : result ∈ support ((sourceHandler configuration created credential correct policy serverKid bounds bit (.inl (.inl query))).run before)) :
    SelectedPrefix configuration created credential result.2.1 ∧
      before.1.1.2.1.initial.transcript <+: result.2.1.1.2.1.initial.transcript ∧
      result.2.1.1.2.1.history.observations = before.1.1.2.1.history.observations := by
  rw [source_ordinary_run] at called
  simp only [support_map] at called
  obtain ⟨actual, _supported, rfl⟩ := called
  refine ⟨?_, List.prefix_append _ _, rfl⟩
  intro dispatch picked
  exact (prior dispatch picked).trans (List.prefix_append _ _)

/-- An actual admitted challenge freezes the previous public prefix and keeps every earlier successful read. -/
theorem challenge_metadata (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (session : Nat) (left right : Slice U8) (before : State)
    (admitted : !before.1.1.2.1.initial.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)
    (result : Option PqxdhServerRegistrationPublication.Response × State)
    (called : result ∈ support ((sourceHandler configuration created credential correct policy serverKid bounds bit
      (.inl (.inr (.build session left right)))).run before)) :
    SelectedPrefix configuration created credential result.2.1 ∧
      before.1.1.2.1.initial.transcript <+: result.2.1.1.2.1.initial.transcript ∧
      result.2.1.1.2.1.history.observations = before.1.1.2.1.history.observations := by
  rw [source_challenge_run configuration created credential correct policy serverKid bounds bit session left right before.1 before.2 admitted] at called
  simp only [support_map] at called
  obtain ⟨actual, _supported, rfl⟩ := called
  refine ⟨?_, List.prefix_append _ _, rfl⟩
  intro dispatch picked
  have same := Option.some.inj picked
  cases same
  exact List.prefix_append _ _

/-- A refused challenge retains its public attempt and every earlier selected prefix and read observation. -/
theorem refused_metadata (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (session : Nat) (left right : Slice U8) (before : State) (prior : SelectedPrefix configuration created credential before.1)
    (refused : ¬(!before.1.1.2.1.initial.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right))
    (result : Option PqxdhServerRegistrationPublication.Response × State)
    (called : result ∈ support ((sourceHandler configuration created credential correct policy serverKid bounds bit
      (.inl (.inr (.build session left right)))).run before)) :
    SelectedPrefix configuration created credential result.2.1 ∧
      before.1.1.2.1.initial.transcript <+: result.2.1.1.2.1.initial.transcript ∧
      result.2.1.1.2.1.history.observations = before.1.1.2.1.history.observations := by
  rw [source_refused_run configuration created credential correct policy serverKid bounds bit session left right before.1 before.2 refused] at called
  simp only [mem_support_pure_iff] at called
  cases called
  refine ⟨?_, List.prefix_append _ _, rfl⟩
  intro dispatch picked
  exact (prior dispatch picked).trans (List.prefix_append _ _)

/-- Every original public initial callback extends its transcript and preserves historical successful disclosures. -/
theorem public_metadata (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Domain)
    (before : State) (prior : SelectedPrefix configuration created credential before.1)
    (result : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Range query × State)
    (called : result ∈ support ((sourceHandler configuration created credential correct policy serverKid bounds bit (.inl query)).run before)) :
    SelectedPrefix configuration created credential result.2.1 ∧
      before.1.1.2.1.initial.transcript <+: result.2.1.1.2.1.initial.transcript ∧
      result.2.1.1.2.1.history.observations = before.1.1.2.1.history.observations := by
  cases query with
  | inl ordinary => exact ordinary_metadata configuration created credential correct policy serverKid bounds bit ordinary before prior result called
  | inr selected => cases selected with
    | build session left right =>
      by_cases admitted : !before.1.1.2.1.initial.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
      · exact challenge_metadata configuration created credential correct policy serverKid bounds bit session left right before admitted result called
      · exact refused_metadata configuration created credential correct policy serverKid bounds bit session left right before prior admitted result called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.SelectedPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.SelectedPrefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ordinary_metadata' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ordinary_metadata

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.challenge_metadata' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.challenge_metadata

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.refused_metadata' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.refused_metadata

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.public_metadata' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.public_metadata
