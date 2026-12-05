-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent
/-! The actual admitted challenge freezes the exact successful raw Accept/Auth association before Build. Later callback failures, analysis and reads retain that original source tape, with no relation imposed between callback/session/parse ordinals. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh
open RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthReceipts (raws)
open RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthStep (RawMatchesLog)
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

noncomputable def Saved (before : High) : Prop :=
  ∀ dispatch, before.2.1.initial.selected = some dispatch → ∃ frozen, before.2.2 = some frozen ∧
    ∀ raw session, (raw, session) ∈ raws dispatch.publicBefore → RawMatchesLog frozen.2 raw session

noncomputable def Invariant (before : High) : Prop :=
  RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.Invariant configuration created credential before ∧
    Saved configuration created credential before

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)

/-- Actual ordinary callbacks retain the historical authentication tape already frozen at challenge dispatch. -/
theorem ordinary (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : High) (prior : Saved configuration created credential before)
    (result : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Range query × High)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.ordinary configuration created credential correct query).run before)) :
    Saved configuration created credential result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.ordinary, StateT.run, support_map] at supported
  obtain ⟨actual, _called, rfl⟩ := supported
  exact prior

/-- The first actual admitted challenge freezes its same raw packet/Auth table before Build; every refused outer attempt retains the preceding frozen table. -/
theorem challenge (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : High)
    (current : RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.Invariant configuration created credential before)
    (prior : Saved configuration created credential before)
    (result : Option PqxdhServerRegistrationPublication.Response × High)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.challenge configuration created credential correct bit session left right).run before)) :
    Saved configuration created credential result.2 := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.challenge at supported
  dsimp only [StateT.run] at supported
  split at supported
  · simp only [support_map] at supported
    obtain ⟨actual, _called, rfl⟩ := supported
    intro dispatch selected
    cases selected
    exact ⟨before.1.1, rfl, current.2⟩
  · simp only [mem_support_pure_iff] at supported
    cases supported
    exact prior

/-- Original analysis callbacks retain the same frozen successful receipt/Auth relation. -/
theorem source_step (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : High) (prior : Saved configuration created credential before)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × High)
    (supported : result ∈ support ((sourceStep configuration created credential correct query).run before)) :
    Saved configuration created credential result.2 := by
  simp only [sourceStep, StateT.run, support_map] at supported
  obtain ⟨actual, _called, rfl⟩ := supported
  exact prior

/-- Arbitrary adaptive legacy source work retains that original frozen relation. -/
theorem lower (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : High) (prior : Saved configuration created credential before) (result : A × High)
    (supported : result ∈ support ((simulateQ (sourceStep configuration created credential correct) work).run before)) :
    Saved configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (Saved configuration created credential)
    (fun query current held next called => source_step configuration created credential correct query current held next called)
    work before prior result supported

/-- Every complete actual high query retains the same frozen raw/Auth association independently of its native result. -/
theorem query_saved (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : High)
    (current : RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.Invariant configuration created credential before)
    (prior : Saved configuration created credential before)
    (result : (Spec (source := source) (KemSK := KemSK)).Range selected × High)
    (supported : result ∈ support ((handler configuration created credential correct serverKid bounds bit selected).run before)) :
    Saved configuration created credential result.2 := by
  cases selected with
  | inl selected => cases selected with
    | inl selected => cases selected with
      | inl selected => exact ordinary configuration created credential correct selected before prior result supported
      | inr selected => cases selected with
        | build session left right => exact challenge configuration created credential correct bit session left right before current prior result supported
    | inr selected =>
      simp only [handler, secrecy, StateT.run, support_map] at supported
      obtain ⟨actual, called, rfl⟩ := supported
      exact lower configuration created credential correct _ before prior actual called
  | inr request =>
    simp only [handler, readOperation, StateT.run, mem_support_pure_iff] at supported
    cases supported
    exact prior

/-- Actual complete queries maintain current packet provenance and frozen provenance together. -/
theorem query (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : High) (prior : Invariant configuration created credential before)
    (result : (Spec (source := source) (KemSK := KemSK)).Range selected × High)
    (supported : result ∈ support ((handler configuration created credential correct serverKid bounds bit selected).run before)) :
    Invariant configuration created credential result.2 :=
  ⟨RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.query configuration created credential correct
      serverKid bounds bit selected before prior.1 result supported,
    query_saved configuration created credential correct serverKid bounds bit selected before prior.1 prior.2 result supported⟩

/-- The full adaptive source/root execution retains the same raw packet at every public successful accept receipt, both currently and at the exact frozen carrier. -/
theorem program (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : High) (prior : Invariant configuration created credential before) (result : A × High)
    (supported : result ∈ support ((simulateQ (handler configuration created credential correct serverKid bounds bit) work).run before)) :
    Invariant configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (Invariant configuration created credential)
    (fun selected current held next called => query configuration created credential correct serverKid bounds bit selected current held next called)
    work before prior result supported

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual empty initial instrumentation has no frozen receipt association; source initialization supplies the clock and actual full token coverage. -/
theorem initial (before : Base)
    (clock : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.Invariant configuration created credential before) :
    Invariant configuration created credential (before, {}, none) :=
  ⟨RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthCurrent.initial configuration created credential before clock,
    fun _ selected => by cases selected⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The unchanged frozen acceptOf bytes identify that exact historical Auth at the returned session handle. -/
theorem lookup (current : High) (maintained : Invariant configuration created credential current)
    (dispatch : RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Dispatch R)
    (selected : current.2.1.initial.selected = some dispatch) (raw : Pqxdh.Bytes)
    (accepted : PqxdhDeploymentTranscript.acceptOf
      (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix dispatch.publicBefore) dispatch.session = some raw) :
    ∃ frozen, current.2.2 = some frozen ∧ RawMatchesLog frozen.2 raw dispatch.session := by
  obtain ⟨frozen, stored, same⟩ := maintained.2 dispatch selected
  exact ⟨frozen, stored, same raw dispatch.session
    (RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthReceipts.accepted_mem dispatch.publicBefore raw dispatch.session accepted)⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Decoded public receipt membership has the same actual frozen authentication packet and session as a corollary of exact raw provenance. -/
theorem lookup_decoded (current : High) (maintained : Invariant configuration created credential current)
    (dispatch : RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Dispatch R)
    (selected : current.2.1.initial.selected = some dispatch) (packet : registration.InitPacket)
    (member : RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.Receipt.accept packet dispatch.session ∈
      RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.publicReceipts wire dispatch.publicBefore) :
    ∃ frozen, current.2.2 = some frozen ∧ ∃ auth,
      (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.scan frozen.2
        RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty).tokens dispatch.session = some auth ∧
      RegistrationNativeWire.readInit wire (TranscriptAuthParts.absSlice auth.packet) = some packet := by
  obtain ⟨frozen, stored, same⟩ := maintained.2 dispatch selected
  obtain ⟨raw, present, parsed⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthReceipts.decoded_mem wire dispatch.publicBefore packet dispatch.session member
  obtain ⟨auth, recorded, actualBytes⟩ := same raw dispatch.session present
  exact ⟨frozen, stored, auth, recorded, by simpa only [actualBytes] using parsed⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen.ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen.ordinary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen.challenge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen.challenge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen.source_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen.source_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen.lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen.lower

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen.query_saved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen.query_saved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen.initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen.lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen.lookup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen.lookup_decoded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthFrozen.lookup_decoded
