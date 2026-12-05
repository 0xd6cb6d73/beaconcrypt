-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationLink
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOrigins
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram
/-! Every installed Server stream retains its actual Build-opening handle/token/Auth occurrence and full original initialization equation, through the complete same source schedule. The extra relation is computed from the existing private source tape and chronological opening map, not by root/candidate equality. All old source kernel-position invariants are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationOrigins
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

noncomputable def Linked (current : State) : Prop :=
  ∀ identifier origin, (scan current.1.2 empty).roots (.serverPeer identifier) = some origin →
    ∃ handle authentication initial hashed,
      origin.birth = .server initial hashed ∧
      (∃ control pin availability application,
        RegistrationAd.ServerAdmission control pin availability authentication.registration.agreement application initial) ∧
      origin.birth.root = authentication.registration.agreement.root ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Linked (setup := setup) current.2.2 handle authentication ∧
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan current.1.2).builds origin.callback =
        some ⟨handle, some authentication.registration, some authentication⟩

noncomputable def Invariant (current : State) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOrigins.Invariant configuration created credential current ∧
    Linked configuration created credential current

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)

/-- Every original joined source callback retains earlier exact Build captures; the callback/source support is derived internally. -/
theorem query_retained (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : State) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (ordinal : Nat)
    (earlier : ordinal ≤ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan before.1.2).authentication.position)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct query).run before)) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan after.1.2).builds ordinal =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan before.1.2).builds ordinal := by
  have paired := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support configuration created credential correct query before after reply supported
  have source := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source configuration created credential query before.1 after.1 reply paired.1
  have folded := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationStages.source_callback configuration created query
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential before.1)
    (.ok (reply, RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1)),
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1).backend)
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.empty source
  change RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan after.1.2 =
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.step _
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.step _
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan before.1.2)) at folded
  rw [folded]
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.step_retained _ _ ordinal
    (le_trans earlier (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.step_position _ _))]
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.step_retained _ _ ordinal earlier

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem linked_keep (before after : State) (handle : Nat)
    (authentication : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.Receipt)
    (linked : RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Linked (setup := setup) before.2.2 handle authentication)
    (ordered : RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.Prefix before.2.2 after.2.2) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Linked (setup := setup) after.2.2 handle authentication := by
  obtain ⟨accepted, birth, receipt, reached, matched, ordinal, command, frontier⟩ := linked
  exact ⟨accepted, birth, receipt,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.retained ordered receipt.root reached,
    matched, ordinal, command, frontier⟩

private theorem keep_at (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : State) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (identifier : U64) (origin : Origin)
    (selected : (scan before.1.2 empty).roots (.serverPeer identifier) = some origin)
    (prior : Linked configuration created credential before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct query).run before)) :
    ∃ handle authentication initial hashed,
      origin.birth = .server initial hashed ∧
      (∃ control pin availability application,
        RegistrationAd.ServerAdmission control pin availability authentication.registration.agreement application initial) ∧
      origin.birth.root = authentication.registration.agreement.root ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Linked (setup := setup) after.2.2 handle authentication ∧
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan after.1.2).builds origin.callback =
        some ⟨handle, some authentication.registration, some authentication⟩ := by
  obtain ⟨handle, authentication, initial, hashed, kind, began, root, linked, captured⟩ := prior identifier origin selected
  refine ⟨handle, authentication, initial, hashed, kind, began, root,
    linked_keep configuration created credential before after handle authentication linked
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.query_prefix configuration created credential correct query before after reply supported), ?_⟩
  rw [query_retained configuration created credential correct query before after reply origin.callback
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageClockBounds.captured_before before.1.2 (.serverPeer identifier) origin selected) supported]
  exact captured

private theorem keep (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : State) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (frame : ∀ identifier, (scan after.1.2 empty).roots (.serverPeer identifier) = (scan before.1.2 empty).roots (.serverPeer identifier))
    (prior : Linked configuration created credential before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct query).run before)) :
    Linked configuration created credential after := by
  intro identifier origin selected
  rw [frame identifier] at selected
  exact keep_at configuration created credential correct query before after reply identifier origin selected prior supported

/-- Complete actual callbacks retain each installed Server stream's exact consumed source session and original Auth occurrence, even when different roots or candidates have equal bytes. -/
theorem query (selected : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before after : State)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range selected)
    (prior : Invariant configuration created credential before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct selected).run before)) :
    Invariant configuration created credential after := by
  classical
  refine ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOrigins.query configuration created credential correct selected before after reply prior.1 supported, ?_⟩
  by_cases quiet : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.Quiet selected
  · have paired := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support configuration created credential correct selected before after reply supported
    have roots := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.roots_step configuration created credential selected quiet before.1 after.1 reply empty paired.1
    exact keep configuration created credential correct selected before after reply (fun identifier => congrFun roots (.serverPeer identifier)) prior.2 supported
  · cases selected with
    | inr refused => exact (quiet trivial).elim
    | inl core => cases core with
      | inl coin => exact (quiet trivial).elim
      | inr command => cases command with
        | build handle payload => cases reply with
          | none =>
            have frame := RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame.build_none configuration created credential correct before after handle payload empty supported
            exact keep configuration created credential correct (.inl (.inr (.build handle payload))) before after none
              (fun identifier => congrFun frame (.serverPeer identifier)) prior.2 supported
          | some response =>
            obtain ⟨newOrigin, authentication, initial, hashed, assigned, kind, began, root, linked, captured⟩ :=
              RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationLink.built configuration created credential correct before after handle payload response prior.1.1 supported
            intro identifier origin selected
            by_cases same : identifier = response.keyId
            · subst identifier
              rw [assigned, Function.update_self, Option.some.injEq] at selected
              subst origin
              exact ⟨handle, authentication, initial, hashed, kind, began, root, linked, captured⟩
            · have different : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner.serverPeer identifier ≠ .serverPeer response.keyId := by
                intro equal; cases equal; exact same rfl
              rw [assigned, Function.update_of_ne different] at selected
              exact keep_at configuration created credential correct (.inl (.inr (.build handle payload))) before after (some response)
                identifier origin selected prior.2 supported
        | finish owner packet =>
          exact keep configuration created credential correct (.inl (.inr (.finish owner packet))) before after reply
            (fun identifier => RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame.finish
              configuration created credential correct before after owner packet reply empty identifier supported) prior.2 supported
        | _ => exact (quiet trivial).elim

/-- Arbitrary adaptive original source work preserves full Server origin/authentication occurrence association alongside all kernel positions. -/
theorem program (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A) (before after : State) (reply : A)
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
/-- Every current source Server kernel chooses the exact captured consumed handle/Auth for its own Build occurrence, rather than any authentication with equal root bytes. -/
theorem lookup (current : State) (maintained : Invariant configuration created credential current)
    (identifier : U64) (kernel : beaconcrypt_core.ratchet.concrete.ConcreteRatchetKernel)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel configuration.views (.serverPeer identifier)
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential current.1)) = some kernel) :
    ∃ origin handle authentication initial hashed,
      (scan current.1.2 empty).roots (.serverPeer identifier) = some origin ∧
      origin.birth = .server initial hashed ∧
      (∃ control pin availability application,
        RegistrationAd.ServerAdmission control pin availability authentication.registration.agreement application initial) ∧
      origin.birth.root = authentication.registration.agreement.root ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Linked (setup := setup) current.2.2 handle authentication ∧
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan current.1.2).builds origin.callback =
        some ⟨handle, some authentication.registration, some authentication⟩ ∧
      RawCtxPositionedOwner.Positioned setup.source.crypto
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins setup.source origin.birth).1
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins setup.source origin.birth).2 kernel := by
  obtain ⟨origin, _handle, _authentication, recorded, _kind, _root, _linked, positioned⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOrigins.lookup configuration created credential current maintained.1 identifier kernel selected
  obtain ⟨handle, authentication, initial, hashed, kind, began, root, linked, captured⟩ := maintained.2 identifier origin recorded
  exact ⟨origin, handle, authentication, initial, hashed, recorded, kind, began, root, linked, captured, positioned⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationOrigins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationOrigins.query_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationOrigins.query_retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationOrigins.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationOrigins.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationOrigins.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationOrigins.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationOrigins.lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationOrigins.lookup
