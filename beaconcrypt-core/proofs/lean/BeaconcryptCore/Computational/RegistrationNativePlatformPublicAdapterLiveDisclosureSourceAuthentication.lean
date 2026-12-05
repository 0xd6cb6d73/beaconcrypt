-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicationLocal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryRosterRun
import BeaconcryptCore.Computational.RegistrationNativePlatformNativeBundleFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport
/-! Actual successful Accept callbacks accept only concrete decoded packets, and every chronological authentication receipt retains that parsing fact through later token consumption and arbitrary callbacks. The proof uses the original SDK/source and audit erasures rather than an assumed receipt interpretation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthentication
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyFrame (Extension introduced)
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyAdapter (rawIntroduced)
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




local notation "Base" => RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential
local notation "Private" => RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential
local notation "model" => RegistrationNativePlatformPublicAdapterAuditLowModel.model (n := n) configuration created credential
local notation "dispatch" => RegistrationNativePlatformPublicAdapterDispatcher.calls (n := n) configuration created credential
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology (Receipt scan empty close)

/-- The actual successful SDK/source callback necessarily parsed the same raw input; no source method equivalence is supplied by the caller. -/
theorem parsed (input : Slice U8) (before after : Base) (handle : Nat)
    (supported : (some handle, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential (.inl (.inr (.accept input)))).run before)) :
    ∃ packet, RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice input) = some packet := by
  let query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain := .inl (.inr (.accept input))
  have erased := RegistrationNativePlatformPublicAdapterLoggedJoint.program_erase configuration created credential
    (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query query) before
  simp only [simulateQ_spec_query] at erased
  have sdk : (some handle, after.1) ∈ support
      ((RegistrationNativePlatformExtractedSdkPublic.handler Private model dispatch query).run before.1) := by
    rw [← erased, support_map]
    exact ⟨(some handle, after), supported, rfl⟩
  have audit : (some handle, after.1.1) ∈ support ((model query).run before.1.1) := by
    have law := RegistrationNativePlatformExtractedSdkPublic.query Private model dispatch query before.1
    simp only [RegistrationNativePlatformExtractedSdkPublic.project] at law
    rw [← law, support_map]
    exact ⟨(some handle, after.1), sdk, rfl⟩
  simp only [query, RegistrationNativePlatformPublicAdapterAuditLowModel.model, QueryImpl.apply_compose,
    RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, simulateQ_spec_query] at audit
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicationLocal.raw_parsed
    configuration created credential input before.1.1 after.1.1 handle audit

def Parsed (history : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.State) : Prop :=
  ∀ handle authentication, history.tokens handle = some authentication →
    ∃ packet, RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire
      (TranscriptAuthParts.absSlice authentication.packet) = some packet

def Invariant (current : Base) : Prop := Parsed (scan current.2 empty)

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations]
  [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto in
/-- The empty chronological source history contains no invented accepted packet. -/
theorem empty_parsed : Parsed empty := by
  intro handle authentication recorded
  cases recorded

/-- Every actual source callback retains concrete parsing for every historical accepted packet, including consumed tokens. -/
theorem query (selected : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : Base) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range selected)
    (prior : Invariant configuration created credential before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential selected).run before)) :
    Invariant configuration created credential after := by
  have changed := RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.callback
    configuration created credential selected before after reply empty supported
  intro handle authentication recorded
  rw [changed] at recorded
  cases selected with
  | inr refused => exact prior handle authentication (by simpa only [close] using recorded)
  | inl core => cases core with
    | inl coin => exact prior handle authentication (by simpa only [close] using recorded)
    | inr command =>
      cases command <;> try exact prior handle authentication (by simpa only [close] using recorded)
      case accept input =>
        cases reply with
        | none => exact prior handle authentication (by simpa only [close] using recorded)
        | some accepted =>
          cases tokenAt : (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
            (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after)).tokens accepted with
          | none => exact prior handle authentication (by simpa only [close, tokenAt] using recorded)
          | some token =>
            simp only [close, tokenAt] at recorded
            by_cases same : handle = accepted
            · subst handle
              simp only [Function.update_self] at recorded
              have receiptEq := Option.some.inj recorded
              subst authentication
              exact parsed configuration created credential input before after accepted supported
            · exact prior handle authentication (by simpa only [Function.update_of_ne same] using recorded)

/-- Complete original adaptive callback programs retain all historical accepted-packet parsing facts. -/
theorem program (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before after : Base) (reply : A) (prior : Invariant configuration created credential before)
    (supported : (reply, after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential) work).run before)) :
    Invariant configuration created credential after :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (Invariant configuration created credential)
    (fun selected current held actual called => query configuration created credential selected current actual.2 actual.1 held called)
    work before prior (reply, after) supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthentication.parsed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthentication.parsed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthentication.empty_parsed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthentication.empty_parsed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthentication.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthentication.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthentication.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthentication.program
