-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOrigins
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconRootBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram
/-! Every current source Beacon stream retains its actual first-record birth and original root occurrence through the full callback history, alongside the already maintained Server roots and complete directional source positions. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOrigins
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
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan empty Origin)


noncomputable def Linked (current : Trace) (owner : Nat) (origin : Origin) : Prop :=
  ∃ agreed birth, ∃ receipt : RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconReceipt.Receipt
    (n := n) (source := source) (KemSK := KemSK) (P := P) setup.source setup.hmac agreed birth,
    origin.birth.root = agreed.root ∧ receipt.root ∈ current.roots ∧
      receipt.root.sourceOrdinal = origin.callback ∧
      ∃ input : Slice U8, receipt.root.callback = some (.inl (.inr (.finish owner input)))

noncomputable def BeaconLinked (current : State) : Prop :=
  ∀ owner origin, (scan current.1.2 empty).roots (.beacon owner) = some origin →
    (∃ initial completed, origin.birth = .beacon initial completed) ∧ Linked (setup := setup) current.2.2 owner origin

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem keep (before after : State)
    (roots : ∀ owner, (scan after.1.2 empty).roots (.beacon owner) = (scan before.1.2 empty).roots (.beacon owner))
    (ordered : RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.Prefix before.2.2 after.2.2)
    (prior : BeaconLinked configuration created credential before) : BeaconLinked configuration created credential after := by
  intro owner origin selected
  rw [roots owner] at selected
  obtain ⟨kind, agreed, birth, receipt, root, present, ordinal, input, command⟩ := prior owner origin selected
  exact ⟨kind, agreed, birth, receipt, root,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.retained ordered receipt.root present,
    ordinal, input, command⟩

private theorem finish_some (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (before after : State) (index : Nat) (input : Slice U8) (application : Pqxdh.Bytes)
    (clock : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.Clock configuration created credential before)
    (prior : BeaconLinked configuration created credential before)
    (supported : (some application, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct
        (.inl (.inr (.finish index input)))).run before)) : BeaconLinked configuration created credential after := by
  obtain ⟨initial, completed, assigned, agreed, receipt, kind, installed, root, ordinal, command, _positioned⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconRootBirth.linked configuration created credential correct
      before after index input application clock supported
  have ordered := RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.query_prefix configuration created credential correct
    (.inl (.inr (.finish index input))) before after (some application) supported
  intro owner origin selected
  by_cases same : owner = index
  · subst owner
    rw [installed, Function.update_self] at selected
    have equal : assigned = origin := Option.some.inj selected
    subst origin
    exact ⟨⟨initial, completed, kind⟩, agreed, after.2.2, receipt, root, receipt.present, ordinal, input, command⟩
  · have different : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner.beacon owner ≠ .beacon index := by
      intro equal
      cases equal
      exact same rfl
    rw [installed, Function.update_of_ne different] at selected
    obtain ⟨oldKind, oldAgreed, birth, oldReceipt, oldRoot, present, oldOrdinal, raw, oldCommand⟩ := prior owner origin selected
    exact ⟨oldKind, oldAgreed, birth, oldReceipt, oldRoot,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.retained ordered oldReceipt.root present,
      oldOrdinal, raw, oldCommand⟩

private theorem quiet_case (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (quiet : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.Quiet query)
    (before after : State) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (prior : BeaconLinked configuration created credential before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct query).run before)) :
    BeaconLinked configuration created credential after := by
  have paired := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support configuration created credential correct
    query before after reply supported
  have roots := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.roots_step configuration created credential
    query quiet before.1 after.1 reply empty paired.1
  exact keep configuration created credential before after (fun owner => congrFun roots (.beacon owner))
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.query_prefix configuration created credential correct
      query before after reply supported) prior

noncomputable def Invariant (current : State) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOrigins.Invariant configuration created credential current ∧
    BeaconLinked configuration created credential current

/-- Every actual callback retains all current Beacon and Server original roots and both complete directional positions, including all failed, malformed, refused and successful registration callbacks. -/
theorem query (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (selected : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before after : State)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range selected)
    (prior : Invariant configuration created credential before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct selected).run before)) :
    Invariant configuration created credential after := by
  classical
  refine ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOrigins.query configuration created credential correct
    selected before after reply prior.1 supported, ?_⟩
  by_cases quiet : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.Quiet selected
  · exact quiet_case configuration created credential correct selected quiet before after reply prior.2 supported
  · cases selected with
    | inr refused => exact (quiet trivial).elim
    | inl core => cases core with
      | inl coin => exact (quiet trivial).elim
      | inr command => cases command with
        | build handle payload =>
          exact keep configuration created credential before after
            (fun owner => RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFrame.build configuration created credential correct
              before after handle payload reply owner supported)
            (RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.query_prefix configuration created credential correct
              (.inl (.inr (.build handle payload))) before after reply supported) prior.2
        | finish index input => cases reply with
          | none =>
            have roots := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFrame.finish_none configuration created credential correct
              before after index input empty supported
            exact keep configuration created credential before after (fun owner => congrFun roots (.beacon owner))
              (RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.query_prefix configuration created credential correct
                (.inl (.inr (.finish index input))) before after none supported) prior.2
          | some application =>
            exact finish_some configuration created credential correct before after index input application prior.1.1.1.1 prior.2 supported
        | _ => exact (quiet trivial).elim

/-- Arbitrary adaptive low work retains every actual Beacon/Server birth and original root occurrence through all subsequent source state changes. -/
theorem program (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A) (before after : State) (reply : A)
    (prior : Invariant configuration created credential before)
    (supported : (reply, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct) work).run before)) :
    Invariant configuration created credential after :=
  PqxdhRecordLiftFlat.support_keep_oracle
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct)
    (Invariant configuration created credential)
    (fun selected current held actual called => query configuration created credential correct selected current actual.2 actual.1 held called)
    work before prior (reply, after) supported

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every current actual source Beacon kernel recovers its own literal birth, original root occurrence and both complete directional positions from the same maintained execution. -/
theorem lookup (current : State) (maintained : Invariant configuration created credential current)
    (owner : Nat) (kernel : beaconcrypt_core.ratchet.concrete.ConcreteRatchetKernel)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel configuration.views (.beacon owner)
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential current.1)) = some kernel) :
    ∃ origin, (scan current.1.2 empty).roots (.beacon owner) = some origin ∧
      (∃ initial completed, origin.birth = .beacon initial completed) ∧
      Linked (setup := setup) current.2.2 owner origin ∧
      RawCtxPositionedOwner.Positioned setup.source.crypto
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins setup.source origin.birth).1
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins setup.source origin.birth).2 kernel := by
  have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.source_recorded setup
    configuration.view configuration.views created credential current.1.1.1.1 current.1.1.2.base
      (scan current.1.2 empty) maintained.1.2.2
  obtain ⟨origin, recorded, positioned⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.lookup setup.source
    configuration.views _ _ actual (.beacon owner) kernel selected
  obtain ⟨kind, linked⟩ := maintained.2 owner origin recorded
  exact ⟨origin, recorded, kind, linked, positioned⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOrigins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOrigins.lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOrigins.lookup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOrigins.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOrigins.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOrigins.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOrigins.program
