-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignation
/-! The initial-public successful designation receipts are included in the actual current typed audit throughout ordinary callbacks, legacy analysis callbacks, challenges and reads. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadDesignation (typedReceipts publicReceipts rawReceipt nativeReply)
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

def Holds (before : High) : Prop :=
  publicReceipts wire before.2.1.initial.transcript ⊆ typedReceipts before.1.1.1.2

/-- One ordinary source callback appends its exact successful receipt while retaining all earlier initial-public receipts. -/
theorem ordinary (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : High) (prior : Holds configuration created credential before)
    (result : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Range query × High)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.ordinary configuration created credential query).run before)) :
    Holds configuration created credential result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.ordinary, StateT.run, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  have appended := RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignation.public_step configuration created credential query before.1 actual called
  change publicReceipts wire
    (before.2.1.initial.transcript ++ [⟨.inl query, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query actual.1⟩]) ⊆
      typedReceipts actual.2.1.1.2
  rw [appended]
  simp only [publicReceipts, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.ordinary_receipt]
  intro receipt present
  rw [List.mem_append] at present ⊢
  exact present.elim (fun earlier => .inl (prior earlier)) (fun current => .inr current)

/-- Every actual legacy analysis inner source callback retains the initial-public receipt subset. -/
theorem source_step (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : High) (prior : Holds configuration created credential before)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × High)
    (supported : result ∈ support ((sourceStep configuration created credential query).run before)) :
    Holds configuration created credential result.2 := by
  simp only [sourceStep, StateT.run, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  exact List.Subset.trans prior (RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignation.low_monotone configuration created credential
    query before.1 actual.2 actual.1 called)

/-- Any adaptive analysis program preserves the subset while retaining all of its actual internal source callbacks. -/
theorem lower (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : High) (prior : Holds configuration created credential before) (result : A × High)
    (supported : result ∈ support ((simulateQ (sourceStep configuration created credential) work).run before)) :
    Holds configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (Holds configuration created credential)
    (fun query current held next called => source_step configuration created credential query current held next called)
    work before prior result supported

/-- The admitted actual challenge and each public refusal retain prior successful receipts without treating Build output as a new designation. -/
theorem challenge (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : High) (prior : Holds configuration created credential before)
    (result : Option PqxdhServerRegistrationPublication.Response × High)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.challenge configuration created credential bit session left right).run before)) :
    Holds configuration created credential result.2 := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.challenge at supported
  dsimp only [StateT.run] at supported
  split at supported
  · simp only [support_map] at supported
    obtain ⟨actual, called, rfl⟩ := supported
    have monotone := RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignation.low_monotone configuration created credential
      (.inl (.inr (.build session (some (if bit then right else left))))) before.1 actual.2 actual.1 called
    change publicReceipts wire
      (before.2.1.initial.transcript ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right actual.1]) ⊆
        typedReceipts actual.2.1.1.2
    simpa only [Holds, publicReceipts, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.publicReceipt,
      RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry,
      Option.toList_none, List.append_nil] using List.Subset.trans prior monotone
  · simp only [mem_support_pure_iff] at supported
    cases supported
    change publicReceipts wire
      (before.2.1.initial.transcript ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right none]) ⊆
        typedReceipts before.1.1.1.2
    simpa only [Holds, publicReceipts, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.publicReceipt,
      RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry,
      Option.toList_none, List.append_nil] using prior

/-- Original test/fresh commands may add actual typed calls but retain every initial-public successful receipt. -/
theorem secrecy (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.Secrecy)
    (before : High) (prior : Holds configuration created credential before)
    (result : Option RawCtxSourceSend.Encrypted × High)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.secrecy configuration created credential serverKid bounds query).run before)) :
    Holds configuration created credential result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.secrecy, StateT.run, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  exact lower configuration created credential _ before prior actual called

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Live disclosure reads add no typed callback and retain the same initial-public designation receipts. -/
theorem read (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : High) (prior : Holds configuration created credential before)
    (result : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × High)
    (supported : result ∈ support ((readOperation configuration created credential request).run before)) :
    Holds configuration created credential result.2 := by
  simp only [readOperation, StateT.run, mem_support_pure_iff] at supported
  cases supported
  exact prior

/-- The complete actual high interface retains the source receipt subset through all initial, legacy-analysis and disclosure callbacks. -/
theorem query (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : High) (prior : Holds configuration created credential before)
    (result : (Spec (source := source) (KemSK := KemSK)).Range selected × High)
    (supported : result ∈ support ((handler configuration created credential serverKid bounds bit selected).run before)) :
    Holds configuration created credential result.2 := by
  cases selected with
  | inl selected => cases selected with
    | inl selected => cases selected with
      | inl selected => exact ordinary configuration created credential selected before prior result supported
      | inr selected => cases selected with
        | build session left right => exact challenge configuration created credential bit session left right before prior result supported
    | inr selected => exact secrecy configuration created credential serverKid bounds selected before prior result supported
  | inr selected => exact read configuration created credential selected before prior result supported

/-- Arbitrary adaptive complete high programs preserve the same actual successful receipt inclusion. -/
theorem program (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : High) (prior : Holds configuration created credential before) (result : A × High)
    (supported : result ∈ support ((simulateQ (handler configuration created credential serverKid bounds bit) work).run before)) :
    Holds configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (Holds configuration created credential)
    (fun selected current held next called => query configuration created credential serverKid bounds bit selected current held next called)
    work before prior result supported

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The initial public transcript is empty at startup; its subset holds for the literal initial Base without an audit or success assumption. -/
theorem initial (before : Base) : Holds configuration created credential (before, {}, none) :=
  List.nil_subset _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.ordinary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.source_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.source_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.lower

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.challenge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.challenge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.secrecy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.secrecy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.read

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignationCurrent.initial
