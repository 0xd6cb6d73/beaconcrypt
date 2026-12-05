-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent
/-! The first admitted actual challenge freezes the successful public designation receipt subset at its exact pre-Build source carrier. Later source callbacks, analysis and disclosures retain that original frozen relation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationFrozen
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadDesignation (typedReceipts publicReceipts)
open RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel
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
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
local notation "Base" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.Base (n := n) configuration created credential
local notation "High" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.State (n := n) configuration created credential
local notation "Private" => RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential
local notation "model" => RegistrationNativePlatformPublicAdapterAuditLowModel.model (n := n) configuration created credential
local notation "calls" => RegistrationNativePlatformPublicAdapterDispatcher.calls (n := n) configuration created credential
local notation "wire" => RegistrationNativeConcreteCodec.wire

def Saved (before : High) : Prop :=
  ∀ receipt, before.2.1.initial.selected = some receipt → ∃ frozen, before.2.2 = some frozen ∧
    publicReceipts wire receipt.publicBefore ⊆ typedReceipts frozen.1.1.2

def Invariant (before : High) : Prop :=
  RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.Holds configuration created credential before ∧
    Saved configuration created credential before

/-- Literal ordinary callbacks preserve the exact frozen receipt carrier independently of later token use or source failure. -/
theorem ordinary (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : High) (prior : Saved configuration created credential before)
    (result : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Range query × High)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.ordinary configuration created credential query).run before)) :
    Saved configuration created credential result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.ordinary, StateT.run, support_map] at supported
  obtain ⟨actual, _called, rfl⟩ := supported
  exact prior

/-- The actual admitted challenge freezes the current public receipt subset before Build; refused attempts retain the earlier snapshot. -/
theorem challenge (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : High)
    (current : RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.Holds configuration created credential before)
    (prior : Saved configuration created credential before)
    (result : Option PqxdhServerRegistrationPublication.Response × High)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.challenge configuration created credential bit session left right).run before)) :
    Saved configuration created credential result.2 := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.challenge at supported
  dsimp only [StateT.run] at supported
  split at supported
  · simp only [support_map] at supported
    obtain ⟨actual, _called, rfl⟩ := supported
    intro receipt selected
    cases selected
    exact ⟨before.1, rfl, current⟩
  · simp only [mem_support_pure_iff] at supported
    cases supported
    exact prior

/-- Every actual legacy inner source callback preserves the frozen pre-Build receipt relation. -/
theorem source_step (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : High) (prior : Saved configuration created credential before)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × High)
    (supported : result ∈ support ((sourceStep configuration created credential query).run before)) :
    Saved configuration created credential result.2 := by
  simp only [sourceStep, StateT.run, support_map] at supported
  obtain ⟨actual, _called, rfl⟩ := supported
  exact prior

/-- Adaptive legacy analysis continuations preserve this same frozen carrier and receipt subset. -/
theorem lower (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : High) (prior : Saved configuration created credential before) (result : A × High)
    (supported : result ∈ support ((simulateQ (sourceStep configuration created credential) work).run before)) :
    Saved configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (Saved configuration created credential)
    (fun query current held next called => source_step configuration created credential query current held next called)
    work before prior result supported

/-- Every query of the actual complete interface retains the frozen relation; only the first admitted Build requires its current receipt subset. -/
theorem query_saved (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : High)
    (current : RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.Holds configuration created credential before)
    (prior : Saved configuration created credential before)
    (result : (Spec (source := source) (KemSK := KemSK)).Range selected × High)
    (supported : result ∈ support ((handler configuration created credential serverKid bounds bit selected).run before)) :
    Saved configuration created credential result.2 := by
  cases selected with
  | inl selected => cases selected with
    | inl selected => cases selected with
      | inl selected => exact ordinary configuration created credential selected before prior result supported
      | inr selected => cases selected with
        | build session left right => exact challenge configuration created credential bit session left right before current prior result supported
    | inr selected =>
      simp only [handler, secrecy, StateT.run, support_map] at supported
      obtain ⟨actual, called, rfl⟩ := supported
      exact lower configuration created credential _ before prior actual called
  | inr request =>
    simp only [handler, readOperation, StateT.run, mem_support_pure_iff] at supported
    cases supported
    exact prior

/-- The actual complete query maintains both current and frozen receipt inclusion together. -/
theorem query (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : High) (prior : Invariant configuration created credential before)
    (result : (Spec (source := source) (KemSK := KemSK)).Range selected × High)
    (supported : result ∈ support ((handler configuration created credential serverKid bounds bit selected).run before)) :
    Invariant configuration created credential result.2 :=
  ⟨RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.query configuration created credential
      serverKid bounds bit selected before prior.1 result supported,
    query_saved configuration created credential serverKid bounds bit selected before prior.1 prior.2 result supported⟩

/-- Every complete adaptive initial/test/fresh/read program retains actual current and frozen source receipt subsets. -/
theorem program (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : High) (prior : Invariant configuration created credential before) (result : A × High)
    (supported : result ∈ support ((simulateQ (handler configuration created credential serverKid bounds bit) work).run before)) :
    Invariant configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (Invariant configuration created credential)
    (fun selected current held next called => query configuration created credential serverKid bounds bit selected current held next called)
    work before prior result supported

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal empty high instrumentation initializes both source receipt subsets without a caller audit premise. -/
theorem initial (before : Base) : Invariant configuration created credential (before, {}, none) :=
  ⟨RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.initial configuration created credential before,
    fun _ selected => by cases selected⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The selected dispatch yields its exact stored pre-Build carrier and included successful designation receipts. -/
theorem lookup (current : High) (maintained : Invariant configuration created credential current)
    (receipt : RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Dispatch R)
    (selected : current.2.1.initial.selected = some receipt) :
    ∃ frozen, current.2.2 = some frozen ∧
      publicReceipts wire receipt.publicBefore ⊆ typedReceipts frozen.1.1.2 :=
  maintained.2 receipt selected

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationFrozen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationFrozen.ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationFrozen.ordinary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationFrozen.challenge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationFrozen.challenge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationFrozen.source_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationFrozen.source_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationFrozen.lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationFrozen.lower

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationFrozen.query_saved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationFrozen.query_saved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationFrozen.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationFrozen.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationFrozen.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationFrozen.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationFrozen.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationFrozen.initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationFrozen.lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationFrozen.lookup
