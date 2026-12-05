-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication
/-! Actual authentication history is linked to historical private root-demand receipts throughout every current source callback. Consuming a token, later failures and repeated root values do not erase or reassign the original occurrence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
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



local notation "State" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology (scan empty)

noncomputable def Linked (current : Trace) (handle : Nat) (authentication : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.Receipt) : Prop :=
  ∃ accepted birth, ∃ receipt : RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt.Receipt
    (n := n) (source := source) (KemSK := KemSK) (P := P) setup.source setup.hmac accepted birth,
    receipt.root ∈ current.roots ∧ authentication.registration = (⟨accepted⟩ : peer.ConsumedRegistration) ∧
      authentication.callback = receipt.root.sourceOrdinal ∧
      receipt.root.callback = some (.inl (.inr (.accept authentication.packet))) ∧
      ∃ opening : RootState, receipt.root.callbackStart = some opening ∧ handle = opening.1.1.1.server.sessions.length

noncomputable def Associated (current : State) : Prop :=
  ∀ handle authentication, (scan current.1.2 empty).tokens handle = some authentication → Linked (setup := setup) current.2.2 handle authentication

/-- Every actual callback preserves the original root occurrence for every source authentication receipt, including the new successful Accept entry. -/
theorem query (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before after : State)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (clock : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.Clock configuration created credential before)
    (prior : Associated configuration created credential before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct query).run before)) :
    Associated configuration created credential after := by
  have ordered := RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.query_prefix
    configuration created credential correct query before after reply supported
  have old (handle : Nat) (authentication : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.Receipt)
      (recorded : (scan before.1.2 empty).tokens handle = some authentication) : Linked (setup := setup) after.2.2 handle authentication := by
    obtain ⟨accepted, birth, receipt, present, registrationEq, ordinal, command, frontier⟩ := prior handle authentication recorded
    exact ⟨accepted, birth, receipt,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.retained ordered receipt.root present,
      registrationEq, ordinal, command, frontier⟩
  have paired := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support
    configuration created credential correct query before after reply supported
  have source := RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.callback
    configuration created credential query before.1 after.1 reply empty paired.1
  intro handle authentication found
  rw [source] at found
  cases query with
  | inr refused => exact old handle authentication (by simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.close] using found)
  | inl core => cases core with
    | inl coin => exact old handle authentication (by simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.close] using found)
    | inr command =>
      cases command <;> try exact old handle authentication (by simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.close] using found)
      case accept input =>
        cases reply with
        | none => exact old handle authentication (by simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.close] using found)
        | some selected =>
          obtain ⟨accepted, receipt, recorded, command, frontier⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.accepted_handle
            configuration created credential correct input before after selected clock supported
          by_cases sameHandle : handle = selected
          · subst handle
            rw [source] at recorded
            have same : authentication = ⟨receipt.root.sourceOrdinal, input, (⟨accepted⟩ : peer.ConsumedRegistration)⟩ :=
              Option.some.inj (found.symm.trans recorded)
            subst authentication
            exact ⟨accepted, after.2.2, receipt, receipt.present, rfl, rfl, command, frontier⟩
          · obtain ⟨_accepted, token, retained, _registration, _receipt⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.accepted_source
              configuration created credential correct input before after selected supported
            rw [RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.accept input selected _ token _ retained] at found
            exact old handle authentication (by simpa only [Function.update_of_ne sameHandle] using found)

noncomputable def Invariant (current : State) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.Invariant configuration created credential current ∧
    Associated configuration created credential current

/-- The internally maintained current source/root clocks, full token coverage and historical root association compose in one actual callback. -/
theorem query_invariant (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before after : State)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (prior : Invariant configuration created credential before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct query).run before)) :
    Invariant configuration created credential after :=
  ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.query_invariant configuration created credential correct
    query before after reply prior.1 supported,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.query configuration created credential correct
      query before after reply prior.1.1 prior.2 supported⟩

/-- Every adaptive original callback program retains the original source authentication/root occurrence after token consumption. -/
theorem program (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A) (before after : State) (reply : A)
    (prior : Invariant configuration created credential before)
    (supported : (reply, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct) work).run before)) :
    Invariant configuration created credential after :=
  PqxdhRecordLiftFlat.support_keep_oracle
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct)
    (Invariant configuration created credential)
    (fun selected current held actual called => query_invariant configuration created credential correct selected current actual.2 actual.1 held called)
    work before prior (reply, after) supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.query_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.query_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.program
