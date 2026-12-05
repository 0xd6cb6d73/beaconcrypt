-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyWitness
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerPreservation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel
/-! The complete high initial/test/fresh/read client retains the actual pre-Build Carrier and its complete authentication history. Dispatch snapshots contain the same source objects as that frozen Carrier, including source tokens consumed by Build. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozen
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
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



open RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel
local notation "Base" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.Base (n := n) configuration created credential
local notation "High" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.State (n := n) configuration created credential
local notation "Auth" => RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.Invariant configuration created credential RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty

/-- A selected dispatch refers to its actual frozen source Carrier and that Carrier's maintained authentication history. -/
def Snapshot (current : High) : Prop :=
  ∀ dispatch, current.2.1.initial.selected = some dispatch →
    ∃ frozen : Base, current.2.2 = some frozen ∧
      dispatch.before = sourceObjects configuration created credential frozen ∧ Auth frozen

def Invariant (current : High) : Prop := Auth current.1 ∧ Snapshot configuration created credential current

private theorem step (selected : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : High) (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range selected × High)
    (prior : Snapshot configuration created credential before)
    (supported : result ∈ support ((sourceStep configuration created credential selected).run before)) :
    Snapshot configuration created credential result.2 := by
  simp only [sourceStep, StateT.run, support_map] at supported
  obtain ⟨actual, _called, same⟩ := supported
  cases same
  exact prior

private theorem lower (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : High) (result : A × High) (prior : Snapshot configuration created credential before)
    (supported : result ∈ support ((simulateQ (sourceStep configuration created credential) work).run before)) :
    Snapshot configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle (sourceStep configuration created credential)
    (Snapshot configuration created credential)
    (fun query current proof actual called => step configuration created credential query current actual proof called)
    work before prior result supported

/-- Every high callback retains the frozen Carrier; the first admitted challenge captures its actual pre-Build state before executing Build. -/
theorem query_snapshot (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : High) (result : (Spec (source := source) (KemSK := KemSK)).Range selected × High)
    (current : Auth before.1) (prior : Snapshot configuration created credential before)
    (supported : result ∈ support ((handler configuration created credential serverKid bounds bit selected).run before)) :
    Snapshot configuration created credential result.2 := by
  cases selected with
  | inl selected => cases selected with
    | inl selected => cases selected with
      | inl selected =>
        simp only [handler, ordinary, StateT.run, support_map] at supported
        obtain ⟨actual, _called, same⟩ := supported
        cases same
        exact prior
      | inr selected => cases selected with
        | build session left right =>
          by_cases admitted : !before.2.1.initial.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
          · simp only [handler, challenge, StateT.run, ite_eq_left admitted, support_map] at supported
            obtain ⟨actual, _called, same⟩ := supported
            cases same
            intro dispatch selected
            change some (⟨session, left, right, bit, sourceObjects configuration created credential before.1,
              before.2.1.initial.transcript⟩ : RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Dispatch R) = some dispatch at selected
            cases selected
            exact ⟨before.1, rfl, rfl, current⟩
          · simp only [handler, challenge, StateT.run, ite_eq_right admitted, mem_support_pure_iff] at supported
            cases supported
            exact prior
    | inr selected =>
      simp only [handler, secrecy, StateT.run, support_map] at supported
      obtain ⟨actual, called, same⟩ := supported
      cases same
      exact lower configuration created credential _ before actual prior called
  | inr request =>
    simp only [handler, readOperation, StateT.run, mem_support_pure_iff] at supported
    cases supported
    exact prior

/-- Every complete high query preserves current authentication coverage and its actual frozen challenge association. -/
theorem query (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : High) (result : (Spec (source := source) (KemSK := KemSK)).Range selected × High)
    (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((handler configuration created credential serverKid bounds bit selected).run before)) :
    Invariant configuration created credential result.2 := by
  constructor
  · exact RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerPreservation.query
      configuration created credential (fun stored => Auth stored)
      (fun command initial final reply proof called =>
        RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.query configuration created credential
          command initial final reply RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty proof called)
      serverKid bounds bit selected before result prior.1 supported
  · exact query_snapshot configuration created credential serverKid bounds bit selected before result prior.1 prior.2 supported

/-- Arbitrary full adaptive high clients retain the same frozen Carrier through original test/fresh operations and adaptive reads. -/
theorem program (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : High) (result : A × High) (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((simulateQ (handler configuration created credential serverKid bounds bit) work).run before)) :
    Invariant configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle (handler configuration created credential serverKid bounds bit)
    (Invariant configuration created credential)
    (fun selected current proof actual called => query configuration created credential serverKid bounds bit selected current actual proof called)
    work before prior result supported

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- An existing token selected from the frozen source objects has its actual matching authentication receipt. -/
theorem lookup (current : High) (maintained : Snapshot configuration created credential current)
    (dispatch : RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Dispatch R)
    (selected : current.2.1.initial.selected = some dispatch)
    (token : beaconcrypt_public_wrapper.server.RegistrationOutput)
    (present : dispatch.before.tokens dispatch.session = some token) :
    ∃ frozen receipt, current.2.2 = some frozen ∧
      dispatch.before = sourceObjects configuration created credential frozen ∧
      (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.scan frozen.2
        RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty).tokens dispatch.session = some receipt ∧
      receipt.registration = token.registration := by
  obtain ⟨frozen, stored, same, auth⟩ := maintained dispatch selected
  have actual : (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential frozen)).tokens dispatch.session = some token := by
    simpa only [same, sourceObjects, basePhysical] using present
  obtain ⟨receipt, recorded, equal⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.lookup
    configuration created credential frozen RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty
      auth dispatch.session token actual
  exact ⟨frozen, receipt, stored, same, recorded, equal⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozen.query_snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozen.query_snapshot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozen.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozen.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozen.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozen.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozen.lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozen.lookup
