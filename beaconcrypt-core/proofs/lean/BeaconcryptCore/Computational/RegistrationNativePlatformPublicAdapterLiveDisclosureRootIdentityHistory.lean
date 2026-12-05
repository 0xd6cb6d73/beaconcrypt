-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentity
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep
import BeaconcryptCore.Computational.RegistrationAgreementIdentityFields
import BeaconcryptCore.Computational.RegistrationAuthenticationIdentityFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! Every historical authentication receipt retains the actual decoded packet identity of its same source token. This is maintained through the literal coupled source/root callbacks, including token consumption, failures and extra private legacy operations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentityHistory
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
private theorem pure_apply {T A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : T) : (pure value : StateT T m A) before = pure (value, before) := rfl

private theorem map_apply {T X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : X → Y) (work : StateT T m X) (before : T) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

variable {n :Nat} {I KemSK P E R Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations] [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)



variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable {A : Type}
local notation "NativeState" => RegistrationNativeExperiment.State n KemSK source
local notation "Backend" => RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)
local notation "Book" => RegistrationNativePlatformPublicAdapterArchivalRootService.State
local notation "RootState" => Backend × Book
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace RootState
local notation "Low" => RegistrationNativePlatformPublicAdapterLowSpec.Spec
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)



attribute [local irreducible] RegistrationNativePlatformSourceAccept.authenticate RegistrationWorldAuthentication.begin
  RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation
  RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation

local notation "collector" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation

local notation "Base" => RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential
local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology (Receipt scan empty close)

def Good (authentication : Receipt) : Prop :=
  ∃ packet, RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire
    (TranscriptAuthParts.absSlice authentication.packet) = some packet ∧
    RegistrationAuthenticationParsedIdentity.Matches packet.identity_key
      authentication.registration.agreement.pending.beacon_identity_public_key

def Invariant (current : Base) : Prop :=
  ∀ handle authentication, (scan current.2 empty).tokens handle = some authentication → Good authentication

/-- Every literal coupled callback keeps the actual parsed identity of each historical accepted source token. -/
theorem query (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (selected : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : Joint) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range selected)
    (prior : Invariant configuration created credential before.1)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct selected).run before)) :
    Invariant configuration created credential after.1 := by
  have paired := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support
    configuration created credential correct selected before after reply supported
  have changed := RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.callback
    configuration created credential selected before.1 after.1 reply empty paired.1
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
            (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1)).tokens accepted with
          | none => exact prior handle authentication (by simpa only [close, tokenAt] using recorded)
          | some token =>
            simp only [close, tokenAt] at recorded
            by_cases same : handle = accepted
            · subst handle
              simp only [Function.update_self] at recorded
              have receiptEq := Option.some.inj recorded
              subst authentication
              have collected : (some accepted, RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential after) ∈ support
                  ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low setup checks rootImplementation (.inl (.inr (.accept input)))).run
                    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before)) := by
                simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootHandler, QueryImpl.apply_compose,
                  RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.compile,
                  RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.handler,
                  RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.query_source] using paired.2
              obtain ⟨packet, agreed, parsed, matching, stored⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentity.low_accept
                configuration created credential input _ _ accepted collected
              change after.1.1.1.1.1.server.sessions[accepted]? = some (some (⟨agreed⟩ : peer.ConsumedRegistration)) at stored
              have projection := RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.source_tokens
                configuration created credential after.1 accepted
              unfold RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.table at projection
              rw [stored, tokenAt, Option.map_some] at projection
              have registrationEq : token.registration = (⟨agreed⟩ : peer.ConsumedRegistration) := Option.some.inj projection
              refine ⟨packet, parsed, ?_⟩
              change RegistrationAuthenticationParsedIdentity.Matches packet.identity_key token.registration.agreement.pending.beacon_identity_public_key
              rw [registrationEq]
              exact matching
            · exact prior handle authentication (by simpa only [Function.update_of_ne same] using recorded)

/-- Every actual adaptive original callback program preserves the historical source-token identity relation. -/
theorem program (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before after : Joint) (reply : A) (prior : Invariant configuration created credential before.1)
    (supported : (reply, after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct) work).run before)) :
    Invariant configuration created credential after.1 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (fun current => Invariant configuration created credential current.1)
    (fun selected current held actual called => query configuration created credential correct selected current actual.2 actual.1 held called)
    work before prior (reply, after) supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentityHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentityHistory.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentityHistory.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentityHistory.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentityHistory.program
