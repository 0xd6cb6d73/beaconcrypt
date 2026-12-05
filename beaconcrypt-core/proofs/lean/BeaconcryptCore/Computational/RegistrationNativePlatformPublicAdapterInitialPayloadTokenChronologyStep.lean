-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStages
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBundleRoots
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterBuildLoggedPhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterPinArrays
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterConfiguration
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryExperiment
/-! The complete actual source dispatcher appends one opening and closing around internal stage-only observations. Folding those stages preserves authentication receipts and the exact source callback clock, including all failure outcomes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick note Request)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
open RegistrationNativePlatformSdkReification (Backend)
open AdapterPublicServerBuildBody (Server)
open AdapterPublicServerBuildTrace (Publication)
open RegistrationNativePlatformPublicAdapterSourceTrace (Stage)
open AdapterPublicWrapperStorage
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins
local notation "codec" => RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
local notation "allocation" => RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin
local notation "helper" => RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame
local notation "writer" => RegistrationNativePlatformConcreteSource.writer configuration.reservePackets
local notation "State" => RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P
local notation "Objects" => RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R
local notation "Outcome" => RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P (Option PqxdhServerRegistrationPublication.Response)

variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
local notation "Base" => RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential
local notation "History" => RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.State
local notation "Private" => RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential
local notation "model" => RegistrationNativePlatformPublicAdapterAuditLowModel.model (n := n) configuration created credential
local notation "calls" => RegistrationNativePlatformPublicAdapterDispatcher.calls (n := n) configuration created credential


open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology (scan close Receipt)
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage (Covered)
local notation "table" => RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.table

def Invariant (seed : History) (current : Base) : Prop := Covered (scan current.2 seed) (table current.1.1)

/-- The maintained original callback records exactly its source opening, actual returned objects and actual closing. -/
theorem callback (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : Base) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (seed : History)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before)) :
    scan after.2 seed = close query
      (.ok (reply, RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after)))
      { scan before.2 seed with position := (scan before.2 seed).position + 1 } := by
  exact RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStages.source_callback
    configuration created query _ _ seed
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source configuration created credential query before after reply supported)

/-- Every supported actual callback preserves complete token authentication provenance, with no whole-run correspondence premise. -/
theorem query (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : Base) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (seed : History)
    (prior : Invariant configuration created credential seed before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before)) :
    Invariant configuration created credential seed after := by
  unfold Invariant
  rw [callback configuration created credential query before after reply seed supported]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.close_covered
    (table before.1.1) (table after.1.1) _ query reply _
    (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.source_tokens configuration created credential after)
    (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.logged_step configuration created credential query before after reply supported)
    (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.opened_covered _ _ prior)

/-- Authentication time survives every later actual callback, including consuming Build, failures and later fresh accepts. -/
theorem retained (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : Base) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (seed : History)
    (prior : Invariant configuration created credential seed before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before))
    (handle : Nat) (receipt : Receipt) (recorded : (scan before.2 seed).tokens handle = some receipt) :
    (scan after.2 seed).tokens handle = some receipt := by
  rw [callback configuration created credential query before after reply seed supported]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.close_retained
    (table before.1.1) (table after.1.1) _ query reply _
    (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.logged_step configuration created credential query before after reply supported)
    (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.opened_covered _ _ prior) handle receipt recorded

/-- An actual chronological callback path retains authentication provenance without reconstructing any secret from a public handle. -/
theorem path (before after : Base)
    (actualCalls : List (RegistrationNativeStageTrace.Call RegistrationNativePlatformPublicAdapterLowSpec.Spec Base))
    (actual : RegistrationNativeStageTrace.Path
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential) before actualCalls after)
    (seed : History) (prior : Invariant configuration created credential seed before) :
    Invariant configuration created credential seed after := by
  revert prior
  induction actual with
  | nil => exact fun prior => prior
  | cons call called _rest _last _following ih =>
    intro prior
    exact ih (query configuration created credential call.query call.before call.after call.reply seed prior called)

/-- Every actual adaptive live-read client retains the same current-token authentication receipts. -/
theorem program {A : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.Spec
      (source := source) (KemSK := KemSK)) A)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.State (n := n) configuration created credential)
    (result : A × RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.State (n := n) configuration created credential)
    (seed : History) (prior : Invariant configuration created credential seed before.1)
    (supported : result ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler configuration created credential) work).run before)) :
    Invariant configuration created credential seed result.2.1 := by
  obtain ⟨actualCalls, actual⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.original_path
    configuration created credential work before result supported
  exact path configuration created credential before.1 result.2.1 actualCalls actual seed prior


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual current source token selects a historical receipt with the same complete authenticated registration. -/
theorem lookup (current : Base) (seed : History)
    (maintained : Invariant configuration created credential seed current) (handle : Nat)
    (token : beaconcrypt_public_wrapper.server.RegistrationOutput)
    (selected : (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential current)).tokens handle = some token) :
    ∃ receipt, (scan current.2 seed).tokens handle = some receipt ∧ receipt.registration = token.registration := by
  have fields := RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.source_tokens
    configuration created credential current handle
  rw [selected, Option.map_some] at fields
  cases found : (table current.1.1)[handle]? with
  | none => simp [found] at fields
  | some optional => cases optional with
    | none => simp [found] at fields
    | some registration =>
      simp only [found, Option.join_some] at fields
      have same : token.registration = registration := Option.some.inj fields
      obtain ⟨receipt, recorded, equal⟩ := maintained.live handle registration found
      exact ⟨receipt, recorded, equal.trans same.symm⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.callback

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.path

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.lookup
