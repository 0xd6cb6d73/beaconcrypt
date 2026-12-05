-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileQueryRead
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandlesStartup
/-! The initial compiler derives its local selection and actual owner-handle alignment from the original source-clock callbacks. No execution invariant is required from the caller of the eventual initialized compiler. -/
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

/-- Local physical linkage and current/frozen owner handles retained by each actual source callback. -/
def Linked (before : Knowledge) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.InitialLinked configuration created credential
    (RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.toClock configuration created credential before).1.1
    (RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.toClock configuration created credential before).2 ∧
  RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.InitialAligned configuration created credential
    (RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.toClock configuration created credential before).1.1

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The local physical linkage supplies the concrete client admission capture shape. -/
theorem linked_capture (before : Knowledge) (held : Linked configuration created credential before) :
    Capture configuration created credential before := by
  intro selected
  rcases held.1 with absent | ⟨dispatch, clock, frozen, payload, picked, timed, stored, _⟩
  · change before.1.2.1.initial.selected = none ∧ _ at absent
    simp only [absent.1, Option.isSome_none, Bool.false_eq_true] at selected
  · change before.1.2.1.clock = some clock at timed
    change before.1.2.2 = some frozen at stored
    simp only [stored, timed, Option.isSome_some, and_self]

/-- Each genuine joined production callback retains physical selection linkage and actual owner handles. -/
theorem knowledge_linked (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (query : (Combined).Domain) (before : Knowledge) (held : Linked configuration created credential before)
    (result : (Combined).Range query × Knowledge)
    (called : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.handler configuration created credential correct serverKid bounds bit)
      (RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.production (source := source) (KemSK := KemSK) query)).run before)) :
    Linked configuration created credential result.2 := by
  have projected : (result.1, RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.toClock configuration created credential result.2) ∈
      support ((RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler configuration created credential bit query).run
        (RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.toClock configuration created credential before)) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.joined_query configuration created credential correct serverKid bounds bit query before,
      support_map]
    exact ⟨result, called, rfl⟩
  exact ⟨RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.clock_query_linked configuration created credential bit query _ held.1 _ projected,
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.clock_query_handles configuration created credential bit query _ _ held.2 projected⟩

/-- Stopping a read frames physical linkage; every reached query uses the same actual preservation law. -/
theorem source_linked (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (query : (Combined).Domain) (before : State) (held : Linked configuration created credential before.1)
    (result : (Combined).Range query × State)
    (called : result ∈ support ((sourceHandler configuration created credential correct policy serverKid bounds bit query).run before)) :
    Linked configuration created credential result.2.1 := by
  cases query with
  | inl query =>
    simp only [sourceHandler, StateT.run, support_map] at called
    obtain ⟨actual, supported, rfl⟩ := called
    exact knowledge_linked configuration created credential correct serverKid bounds bit (.inl query) before.1 held actual supported
  | inr request =>
    by_cases stopped : policy before.1.1.2.1.initial.transcript
      (RegistrationNativePlatformPublicAdapterLiveFsServerView.opening configuration created credential before.1.1.1) request = true
    · simp only [sourceHandler, StateT.run, stopped, ite_true, mem_support_pure_iff] at called
      cases called
      exact held
    · simp only [sourceHandler, StateT.run, stopped, Bool.false_eq_true, ite_false, support_map] at called
      obtain ⟨actual, supported, rfl⟩ := called
      exact knowledge_linked configuration created credential correct serverKid bounds bit (.inr request) before.1 held actual supported

/-- Any adaptive stopped initial/read program preserves the actual physical local invariant. -/
theorem source_program_linked {Value : Type} (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp Combined Value) (before : State) (held : Linked configuration created credential before.1)
    (result : Value × State)
    (called : result ∈ support ((simulateQ (sourceHandler configuration created credential correct policy serverKid bounds bit) work).run before)) :
    Linked configuration created credential result.2.1 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (fun current => Linked configuration created credential current.1)
    (fun query current prior actual supported => source_linked configuration created credential correct policy serverKid bounds bit query current prior actual supported)
    work before held result called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Linked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.linked_capture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.linked_capture

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.knowledge_linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.knowledge_linked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.source_linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.source_linked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.source_program_linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.source_program_linked
