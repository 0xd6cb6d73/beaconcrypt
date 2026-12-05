-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileMetadata
/-! A raised initial ghost flag has an actual successful historical disclosure at a stable stopped address of the current public designation transcript. Original public calls retain those observations and only extend the transcript. -/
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

/-- A successful historical disclosure is at a stable protected address of the current original designation prefix. -/
def Witnessed {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (before : Knowledge) : Prop :=
  ∃ entry ∈ before.1.2.1.history.observations, entry.2.2.isSome = true ∧
    RegistrationNativePlatformPublicAdapterLiveFsStopRule.stableStop target
      (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.1.2.1.initial.transcript) entry.2.1 = true

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every concrete initial stop is an actual returned secret at a stable protected address, under the actual maintained roster. -/
theorem policy_witness {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (before : Knowledge) (held : Linked configuration created credential before)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (stopped : stopPolicy created credential target before.1.2.1.initial.transcript
      (RegistrationNativePlatformPublicAdapterLiveFsServerView.opening configuration created credential before.1.1) request = true) :
    (readReply configuration created credential request before).isSome = true ∧
      RegistrationNativePlatformPublicAdapterLiveFsStopRule.stableStop target
        (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.1.2.1.initial.transcript) request = true := by
  have triggered := RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.native_trigger created credential target
    (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.1.2.1.initial.transcript)
    before.1.1.1.1.1.1.1 held.2.1.1 request
  have parts := Bool.and_eq_true_iff.mp (triggered.trans stopped)
  refine ⟨parts.2, RegistrationNativePlatformPublicAdapterLiveFsStopRule.stableStop_of_stopRequest target _ _ request ?_ parts.1⟩
  intro index handle found
  simp only [RegistrationNativePlatformPublicAdapterLiveFsStopRule.roster, List.getElem?_map, Option.map_eq_some_iff] at found
  obtain ⟨owner, present, rfl⟩ := found
  exact held.2.1.1.2 index owner present

/-- The original-read ghost retains actual selection linkage and current/frozen owner handles. -/
theorem ghost_linked (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (query : (Combined).Domain) (before : State) (prior : Linked configuration created credential before.1)
    (result : (Combined).Range query × State)
    (called : result ∈ support ((ghostHandler configuration created credential correct policy serverKid bounds bit query).run before)) :
    Linked configuration created credential result.2.1 := by
  have projected : (result.1, result.2.1) ∈ support
      ((originalHandler configuration created credential correct serverKid bounds bit query).run before.1) := by
    rw [← ghost_query_erase configuration created credential correct policy serverKid bounds bit query before, support_map]
    exact ⟨result, called, rfl⟩
  exact knowledge_linked configuration created credential correct serverKid bounds bit query before.1 prior (result.1, result.2.1) projected

/-- The original-read ghost keeps actual source linkage, selected prefix and successful disclosure evidence for its flag. -/
def GhostInv {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (before : State) : Prop :=
  Linked configuration created credential before.1 ∧ SelectedPrefix configuration created credential before.1 ∧
    (before.2 = true → Witnessed configuration created credential target before.1)

/-- Each original callback retains the exact historical successful disclosure that raised the ghost flag. -/
theorem ghost_seen_step {budget : PqxdhDeploymentInterface.Budget}
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (query : (Combined).Domain) (before : State) (prior : GhostInv configuration created credential target before)
    (result : (Combined).Range query × State)
    (called : result ∈ support ((ghostHandler configuration created credential correct
      (stopPolicy created credential target) serverKid bounds bit query).run before)) :
    GhostInv configuration created credential target result.2 := by
  refine ⟨ghost_linked configuration created credential correct (stopPolicy created credential target) serverKid bounds bit query before prior.1 result called, ?_⟩
  cases query with
  | inl query =>
    have facts := public_metadata configuration created credential correct (stopPolicy created credential target) serverKid bounds bit
      query before prior.2.1 result called
    refine ⟨facts.1, fun flagged => ?_⟩
    have sameFlag : result.2.2 = before.2 := by
      simp only [ghostHandler, sourceHandler, StateT.run, support_map] at called
      obtain ⟨actual, _supported, rfl⟩ := called
      rfl
    obtain ⟨entry, member, returned, stopped⟩ := prior.2.2 (sameFlag.symm.trans flagged)
    have grows : RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.1.1.2.1.initial.transcript <+:
        RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix result.2.1.1.2.1.initial.transcript := by
      obtain ⟨later, same⟩ := facts.2.1
      refine ⟨RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix later, ?_⟩
      simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix, List.filterMap_append] using
        congrArg RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix same
    exact ⟨entry, by rw [facts.2.2]; exact member, returned,
      RegistrationNativePlatformPublicAdapterLiveFsStopRule.stableStop_prefix target _ _ entry.2.1 grows stopped⟩
  | inr request =>
    simp only [ghostHandler, StateT.run, mem_support_pure_iff] at called
    cases called
    refine ⟨prior.2.1, fun flagged => ?_⟩
    rcases Bool.or_eq_true_iff.mp flagged with old | fresh
    · obtain ⟨entry, member, returned, stopped⟩ := prior.2.2 old
      exact ⟨entry, List.mem_append_left _ member, returned, stopped⟩
    · have actual := policy_witness configuration created credential target before.1 prior.1 request fresh
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), actual.1, actual.2⟩

/-- The full adaptive original-read ghost preserves actual successful historical stop evidence and the selected public prefix. -/
theorem ghost_seen_program {Value : Type} {budget : PqxdhDeploymentInterface.Budget}
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp Combined Value) (before : State) (prior : GhostInv configuration created credential target before)
    (result : Value × State)
    (called : result ∈ support ((simulateQ (ghostHandler configuration created credential correct
      (stopPolicy created credential target) serverKid bounds bit) work).run before)) :
    GhostInv configuration created credential target result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (GhostInv configuration created credential target)
    (fun query current held actual supported => ghost_seen_step configuration created credential correct target serverKid bounds bit query current held actual supported)
    work before prior result called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Witnessed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Witnessed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.policy_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.policy_witness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ghost_linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ghost_linked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.GhostInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.GhostInv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ghost_seen_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ghost_seen_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ghost_seen_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ghost_seen_program
