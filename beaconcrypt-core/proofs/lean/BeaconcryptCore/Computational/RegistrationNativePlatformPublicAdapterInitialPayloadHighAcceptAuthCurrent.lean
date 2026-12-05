-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthStep
/-! Successful public raw Accept receipts retain the same historical Auth throughout the actual complete RootHigh execution, including all original analysis and disclosure continuations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh
open RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthReceipts (raws publicRaw rawAccept)
open RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthStep (RawMatches RawMatchesLog)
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


local notation "High" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential
local notation "Base" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential
local notation "wire" => RegistrationNativeConcreteCodec.wire

noncomputable def Receipts (current : High) : Prop :=
  ∀ raw session, (raw, session) ∈ raws current.2.1.initial.transcript → RawMatches configuration created credential current.1 raw session

noncomputable def Invariant (current : High) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.Invariant configuration created credential current.1 ∧
    Receipts configuration created credential current

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)

/-- Actual ordinary callbacks append the same newly authenticated raw receipt and retain all earlier Auth entries through the same returned source state. -/
theorem ordinary (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : High) (prior : Invariant configuration created credential before)
    (result : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Range query × High)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.ordinary configuration created credential correct query).run before)) :
    Invariant configuration created credential result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.ordinary, StateT.run, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  refine ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.query_invariant configuration created credential correct
    (.inl query) before.1 actual.2 actual.1 prior.1 called, ?_⟩
  intro raw session present
  change (raw, session) ∈ raws
    (before.2.1.initial.transcript ++ [⟨.inl query, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query actual.1⟩]) at present
  simp only [raws, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
    RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthReceipts.ordinary, List.mem_append] at present
  rcases present with previous | current
  · exact RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthStep.raw_retained configuration created credential correct
      (.inl query) before.1 actual.2 actual.1 prior.1 called raw session (prior.2 raw session previous)
  · change (raw, session) ∈ (rawAccept query actual.1).toList at current
    exact RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthStep.new_raw configuration created credential correct
      query actual.1 before.1 actual.2 prior.1 called raw session (Option.mem_toList.mp current)

/-- Every actual legacy inner callback retains all public raw/Auth associations and the clock/coverage needed to prevent fresh sessions overwriting old receipts. -/
theorem source_step (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : High) (prior : Invariant configuration created credential before)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × High)
    (supported : result ∈ support ((sourceStep configuration created credential correct query).run before)) :
    Invariant configuration created credential result.2 := by
  simp only [sourceStep, StateT.run, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  refine ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.query_invariant configuration created credential correct
    query before.1 actual.2 actual.1 prior.1 called, ?_⟩
  intro raw session present
  exact RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthStep.raw_retained configuration created credential correct
    query before.1 actual.2 actual.1 prior.1 called raw session (prior.2 raw session present)

/-- Arbitrary actual legacy analysis programs preserve the complete same-packet authentication relation. -/
theorem lower (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : High) (prior : Invariant configuration created credential before) (result : A × High)
    (supported : result ∈ support ((simulateQ (sourceStep configuration created credential correct) work).run before)) :
    Invariant configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (Invariant configuration created credential)
    (fun query current held next called => source_step configuration created credential correct query current held next called)
    work before prior result supported

/-- Actual Build consumes tokens without changing the historical raw authentication entry; rejected outer challenge attempts add no source callback. -/
theorem challenge (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : High) (prior : Invariant configuration created credential before)
    (result : Option PqxdhServerRegistrationPublication.Response × High)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.challenge configuration created credential correct bit session left right).run before)) :
    Invariant configuration created credential result.2 := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.challenge at supported
  dsimp only [StateT.run] at supported
  split at supported
  · simp only [support_map] at supported
    obtain ⟨actual, called, rfl⟩ := supported
    refine ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.query_invariant configuration created credential correct
      (.inl (.inr (.build session (some (if bit then right else left))))) before.1 actual.2 actual.1 prior.1 called, ?_⟩
    intro raw handle present
    change (raw, handle) ∈ raws (before.2.1.initial.transcript ++
      [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right actual.1]) at present
    have previous : (raw, handle) ∈ raws before.2.1.initial.transcript := by
      simpa only [raws, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, publicRaw,
        RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry, List.append_nil] using present
    exact RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthStep.raw_retained configuration created credential correct
      (.inl (.inr (.build session (some (if bit then right else left))))) before.1 actual.2 actual.1 prior.1 called raw handle (prior.2 raw handle previous)
  · simp only [mem_support_pure_iff] at supported
    cases supported
    refine ⟨prior.1, ?_⟩
    intro raw handle present
    change (raw, handle) ∈ raws (before.2.1.initial.transcript ++
      [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right none]) at present
    apply prior.2 raw handle
    simpa only [raws, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, publicRaw,
      RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry, List.append_nil] using present

/-- Every original legacy test/fresh continuation retains the same historical raw packet/Auth association. -/
theorem secrecy (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.Secrecy)
    (before : High) (prior : Invariant configuration created credential before)
    (result : Option RawCtxSourceSend.Encrypted × High)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.secrecy configuration created credential correct serverKid bounds query).run before)) :
    Invariant configuration created credential result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.secrecy, StateT.run, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  exact lower configuration created credential correct _ before prior actual called

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Current live reads preserve historical accepted bytes and source authentication provenance. -/
theorem read (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : High) (prior : Invariant configuration created credential before)
    (result : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × High)
    (supported : result ∈ support ((readOperation configuration created credential request).run before)) :
    Invariant configuration created credential result.2 := by
  simp only [readOperation, StateT.run, mem_support_pure_iff] at supported
  cases supported
  exact prior

/-- The complete actual high query preserves both fresh-session coverage and the exact raw/Auth association. -/
theorem query (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : High) (prior : Invariant configuration created credential before)
    (result : (Spec (source := source) (KemSK := KemSK)).Range selected × High)
    (supported : result ∈ support ((handler configuration created credential correct serverKid bounds bit selected).run before)) :
    Invariant configuration created credential result.2 := by
  cases selected with
  | inl selected => cases selected with
    | inl selected => cases selected with
      | inl selected => exact ordinary configuration created credential correct selected before prior result supported
      | inr selected => cases selected with
        | build session left right => exact challenge configuration created credential correct bit session left right before prior result supported
    | inr selected => exact secrecy configuration created credential correct serverKid bounds selected before prior result supported
  | inr selected => exact read configuration created credential selected before prior result supported

/-- Arbitrary complete adaptive source/root programs retain every successful public raw Accept as the same historical Auth. -/
theorem program (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : High) (prior : Invariant configuration created credential before) (result : A × High)
    (supported : result ∈ support ((simulateQ (handler configuration created credential correct serverKid bounds bit) work).run before)) :
    Invariant configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (Invariant configuration created credential)
    (fun selected current held next called => query configuration created credential correct serverKid bounds bit selected current held next called)
    work before prior result supported

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Empty initial instrumentation needs only the actual cold clock/coverage supplied by initialization; no prior accepted-receipt assumption is needed. -/
theorem initial (before : Base)
    (clock : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.Invariant configuration created credential before) :
    Invariant configuration created credential (before, {}, none) :=
  ⟨clock, fun _ _ impossible => by cases impossible⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.ordinary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.source_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.source_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.lower

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.challenge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.challenge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.secrecy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.secrecy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.read

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.initial
