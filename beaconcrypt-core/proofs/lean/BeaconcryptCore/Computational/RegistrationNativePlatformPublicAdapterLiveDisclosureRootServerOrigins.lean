-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram
/-! Every installed Server peer retains the original consumed session's actual authenticated root recipe through arbitrary current callbacks. Birth kind, complete source positions and historical root association are maintained together; no root is reconstructed from a postkernel or an assumed whole-run equation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOrigins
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

noncomputable def ServerLinked (current : State) : Prop :=
  ∀ identifier origin, (scan current.1.2 empty).roots (.serverPeer identifier) = some origin →
    (∃ initial hashed, origin.birth = .server initial hashed) ∧
      ∃ handle authentication, origin.birth.root = authentication.registration.agreement.root ∧
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Linked (setup := setup) current.2.2 handle authentication

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem keep (before after : State)
    (roots : ∀ identifier, (scan after.1.2 empty).roots (.serverPeer identifier) = (scan before.1.2 empty).roots (.serverPeer identifier))
    (ordered : RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.Prefix before.2.2 after.2.2)
    (prior : ServerLinked configuration created credential before) : ServerLinked configuration created credential after := by
  intro identifier origin selected
  rw [roots identifier] at selected
  obtain ⟨kind, handle, authentication, root, accepted, birth, receipt, reached, matched, ordinal, command, frontier⟩ := prior identifier origin selected
  exact ⟨kind, handle, authentication, root, accepted, birth, receipt,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.retained ordered receipt.root reached,
    matched, ordinal, command, frontier⟩

private theorem quiet_case (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (quiet : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.Quiet query)
    (before after : State) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (prior : ServerLinked configuration created credential before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct query).run before)) :
    ServerLinked configuration created credential after := by
  have paired := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support
    configuration created credential correct query before after reply supported
  have roots := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.roots_step
    configuration created credential query quiet before.1 after.1 reply empty paired.1
  apply keep configuration created credential before after (fun identifier => congrFun roots (.serverPeer identifier))
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.query_prefix
      configuration created credential correct query before after reply supported) prior

private theorem build_some (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (before after : State) (handle : Nat) (payload : Option (Slice U8)) (response : PqxdhServerRegistrationPublication.Response)
    (authentication : RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Invariant configuration created credential before)
    (prior : ServerLinked configuration created credential before)
    (supported : (some response, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct
        (.inl (.inr (.build handle payload)))).run before)) : ServerLinked configuration created credential after := by
  obtain ⟨_token, _assignedOrigin, _present, _root, assigned, _position, _kind⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth.joint configuration created credential correct before after handle payload response supported
  obtain ⟨newOrigin, receipt, installed, newRoot, linked, _position, kind⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth.built configuration created credential correct before after handle payload response authentication supported
  have ordered := RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.query_prefix
    configuration created credential correct (.inl (.inr (.build handle payload))) before after (some response) supported
  intro identifier origin selected
  by_cases same : identifier = response.keyId
  · subst identifier
    have equal : newOrigin = origin := Option.some.inj (installed.symm.trans selected)
    subst origin
    exact ⟨kind, handle, receipt, newRoot, linked⟩
  · have different : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner.serverPeer identifier ≠ .serverPeer response.keyId := by
      intro equal
      cases equal
      exact same rfl
    rw [assigned, Function.update_of_ne different] at selected
    obtain ⟨kind, original, previous, root, accepted, birth, receipt, reached, matched, ordinal, command, frontier⟩ := prior identifier origin selected
    exact ⟨kind, original, previous, root, accepted, birth, receipt,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.retained ordered receipt.root reached,
      matched, ordinal, command, frontier⟩

noncomputable def Invariant (current : State) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Invariant configuration created credential current ∧
    ServerLinked configuration created credential current ∧
    RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep.Invariant configuration created credential empty current.1

/-- Every original actual callback preserves Server origin-to-original-root association and the complete source kernel positions, including failed Build and all Finish outcomes. -/
theorem query (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (selected : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before after : State)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range selected)
    (prior : Invariant configuration created credential before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct selected).run before)) :
    Invariant configuration created credential after := by
  classical
  refine ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.query_invariant
    configuration created credential correct selected before after reply prior.1 supported, ?_, ?_⟩
  · by_cases quiet : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.Quiet selected
    · exact quiet_case configuration created credential correct selected quiet before after reply prior.2.1 supported
    · cases selected with
      | inr refused => exact (quiet trivial).elim
      | inl core => cases core with
        | inl coin => exact (quiet trivial).elim
        | inr command => cases command with
          | build handle payload => cases reply with
            | none =>
              have roots := RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame.build_none
                configuration created credential correct before after handle payload empty supported
              exact keep configuration created credential before after (fun identifier => congrFun roots (.serverPeer identifier))
                (RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.query_prefix configuration created credential correct
                  (.inl (.inr (.build handle payload))) before after none supported) prior.2.1
            | some response => exact build_some configuration created credential correct before after handle payload response prior.1 prior.2.1 supported
          | finish index input =>
            exact keep configuration created credential before after
              (fun identifier => RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame.finish
                configuration created credential correct before after index input reply empty identifier supported)
              (RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.query_prefix configuration created credential correct
                (.inl (.inr (.finish index input))) before after reply supported) prior.2.1
          | _ => exact (quiet trivial).elim
  · exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram.query configuration created credential selected before.1 after.1 reply empty
      prior.2.2 (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support
        configuration created credential correct selected before after reply supported).1

/-- Arbitrary adaptive low work retains every installed Server stream's original root occurrence and both full directional material positions. -/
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
/-- Every actual current Server kernel recovers its literal Server birth, original authenticated root occurrence and complete send/receive positions from the same maintained source run. -/
theorem lookup (current : State) (maintained : Invariant configuration created credential current)
    (identifier : U64) (kernel : beaconcrypt_core.ratchet.concrete.ConcreteRatchetKernel)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel configuration.views (.serverPeer identifier)
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential current.1)) = some kernel) :
    ∃ origin handle authentication,
      (scan current.1.2 empty).roots (.serverPeer identifier) = some origin ∧
      (∃ initial hashed, origin.birth = .server initial hashed) ∧
      origin.birth.root = authentication.registration.agreement.root ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Linked (setup := setup) current.2.2 handle authentication ∧
      RawCtxPositionedOwner.Positioned setup.source.crypto
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins setup.source origin.birth).1
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins setup.source origin.birth).2 kernel := by
  have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.source_recorded setup
    configuration.view configuration.views created credential current.1.1.1.1 current.1.1.2.base
      (scan current.1.2 empty) maintained.2.2
  obtain ⟨origin, recorded, positioned⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.lookup setup.source
    configuration.views _ _ actual (.serverPeer identifier) kernel selected
  obtain ⟨kind, handle, authentication, root, linked⟩ := maintained.2.1 identifier origin recorded
  exact ⟨origin, handle, authentication, recorded, kind, root, linked, positioned⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOrigins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOrigins.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOrigins.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOrigins.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOrigins.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOrigins.lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOrigins.lookup
