-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation
import BeaconcryptCore.Computational.RegistrationNativeKemPublicTarget
import BeaconcryptCore.Computational.RegistrationNativePrekeyEvents
/-! Broad public publication selects actual immutable owner fields in the same frozen source audit. Successful receipt inclusion is sufficient: extra private legacy audit callbacks remain permitted, and neither exact packet equality nor public-key injectivity is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicDesignation
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadDesignation
open RegistrationNativeRawAdapter (TypedSpec)
variable {S : Type}

theorem bundle_mem (transcript : List PqxdhDeploymentInterface.Entry) (owner : Nat) (raw : Pqxdh.Bytes)
    (found : PqxdhDeploymentTranscript.bundleOf transcript owner = some raw) :
    (⟨.inl (.inr (.bundle owner)), some raw⟩ : PqxdhDeploymentInterface.Entry) ∈ transcript := by
  obtain ⟨entry, member, value⟩ := List.exists_of_findSome?_eq_some found
  rcases entry with ⟨((coin | command) | secrecy), reply⟩
  · cases value
  · cases command with
    | bundle index =>
        cases reply with
        | none => cases value
        | some encoded =>
            simp only at value
            split at value
            · rename_i same
              simp only [Option.some.injEq] at value
              subst same value
              exact member
            · cases value
    | _ => cases value
  · cases value

theorem bundle_entry (wire : RegistrationNativeWire.Wire)
    (entry : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry) (index : Nat) (bytes : Pqxdh.Bytes)
    (designated : RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationEntry entry =
      some ⟨.inl (.inr (.bundle index)), some bytes⟩) :
    publicReceipt wire entry = some (.bundle index bytes) := by
  rcases entry with ⟨query, reply⟩
  cases query with
  | inl query => cases query with
    | inl coin => cases designated
    | inr command => cases command <;> cases designated; rfl
  | inr query => cases query; cases designated

/-- A successful broad bundle selector contributes its exact public receipt, with all rejected attempts still present. -/
theorem bundled_mem (wire : RegistrationNativeWire.Wire)
    (entries : List RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry)
    (index : Nat) (bytes : Pqxdh.Bytes)
    (found : PqxdhDeploymentTranscript.bundleOf
      (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix entries) index = some bytes) :
    Receipt.bundle index bytes ∈ publicReceipts wire entries := by
  have member := bundle_mem _ index bytes found
  obtain ⟨entry, present, designated⟩ := List.mem_filterMap.mp member
  exact List.mem_filterMap.mpr ⟨entry, present, bundle_entry wire entry index bytes designated⟩

/-- A retained successful bundle receipt is an actual typed callback with its full before/after source states. -/
theorem typed_bundled_mem (audit : RegistrationNativePlatformPublicAdapterTypedAudit.Audit TypedSpec S)
    (index : Nat) (bytes : Pqxdh.Bytes) (member : Receipt.bundle index bytes ∈ typedReceipts audit) :
    ∃ before after, (⟨.inr (.bundle index), before, .ok (some bytes), after⟩ :
      RegistrationNativeStageTrace.Call TypedSpec S) ∈ audit.calls := by
  obtain ⟨call, present, same⟩ := List.mem_filterMap.mp member
  rcases call with ⟨query, before, reply, after⟩
  cases query with
  | inl coin => cases same
  | inr command =>
    cases command with
    | bundle actual =>
      cases reply with
      | fail error | div => cases same
      | ok value => cases value with
        | none => cases same
        | some raw =>
          simp only [typedReceipt, Option.some.injEq, Receipt.bundle.injEq] at same
          rcases same with ⟨rfl, rfl⟩
          exact ⟨before, after, present⟩
    | create edPin mlPin keyId | accept packet =>
      cases reply with
      | fail error | div => cases same
      | ok value => cases value <;> cases same
    | _ => cases same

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




local notation "AuditState" => RegistrationNativePlatformPublicAdapterAuditLowModel.State n KemSK P source
local notation "wire" => RegistrationNativeConcreteCodec.wire
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Public receipt inclusion and the internally valid source path identify the literal retained owner of every successful public bundle. -/
theorem bundle (current : AuditState)
    (valid : RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath.Invariant configuration created credential current)
    (entries : List RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry)
    (included : publicReceipts wire entries ⊆ typedReceipts current.2)
    (index : Nat) (bytes : Pqxdh.Bytes)
    (found : PqxdhDeploymentTranscript.bundleOf
      (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix entries) index = some bytes) :
    ∃ owner packet, current.1.1.beacons[index]? = some owner ∧
      RegistrationNativeWire.readInit wire bytes = some packet ∧
      (PqxdhRefinement.absBytes packet.pre_key).drop 64 = PqxdhEd25519EufCma.prekeyMessage (PqxdhPhase2InputBytes.word owner.prekeyPublic) ∧
      PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some (setup.joint.publicKeys owner.identitySeed).ed25519 := by
  obtain ⟨before, after, member⟩ := typed_bundled_mem current.2 index bytes (included (bundled_mem wire entries index bytes found))
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath.bundle configuration created credential
    current valid index bytes before after member

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The unchanged broad identity/PQ publication relation yields an actual retained honest owner identity, without an exact accepted-packet or ML-enrollment condition. -/
theorem publishes_identity (current : AuditState)
    (valid : RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath.Invariant configuration created credential current)
    (entries : List RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry)
    (included : publicReceipts wire entries ⊆ typedReceipts current.2)
    (accepted : PqxdhEd25519EufCma.Phase1Candidate) (pqKey : PqxdhKemIndCca.MlKem768PublicKey) (index : Nat)
    (published : PqxdhDeploymentTranscript.Publishes (RegistrationNativeWire.ledgerCodec canonical)
      (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix entries) accepted pqKey index) :
    ∃ owner, current.1.1.beacons[index]? = some owner ∧
      accepted.identityKey = PqxdhEd25519EufCma.encodedIdentity (setup.joint.publicKeys owner.identitySeed).ed25519 := by
  obtain ⟨packet, publishedFound, identityMatches, _pqMatches⟩ := published
  obtain ⟨raw, bundled, packetRead⟩ := Option.bind_eq_some_iff.mp publishedFound
  obtain ⟨owner, nativePacket, ownerAt, parsed, _prekey, identity⟩ :=
    bundle configuration created credential current valid entries included index raw bundled
  rw [RegistrationNativeKemPublicTarget.candidate_read canonical raw nativePacket parsed] at packetRead
  have samePacket := Option.some.inj packetRead
  rw [← samePacket] at identityMatches
  have canonicalIdentity := (PqxdhEd25519EufCma.parseIdentity_eq_some_iff _ _).mp identity
  exact ⟨owner, ownerAt, identityMatches.symm.trans canonicalIdentity⟩

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The same public bundle fixes its actual immutable prekey through every later callback and owner phase. -/
theorem published_prekey (current : AuditState)
    (valid : RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath.Invariant configuration created credential current)
    (entries : List RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry)
    (included : publicReceipts wire entries ⊆ typedReceipts current.2)
    (index : Nat) (raw : Pqxdh.Bytes)
    (found : PqxdhDeploymentTranscript.bundleOf
      (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix entries) index = some raw) :
    ∃ owner, current.1.1.beacons[index]? = some owner ∧
      RegistrationNativePrekeyEvents.publishedAt (RegistrationNativeWire.ledgerCodec canonical)
        (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix entries) index =
          some (PqxdhPhase2InputBytes.word owner.prekeyPublic) := by
  obtain ⟨owner, packet, ownerAt, parsed, prekey, _identity⟩ := bundle configuration created credential current valid entries included index raw found
  refine ⟨owner, ownerAt, ?_⟩
  simp only [RegistrationNativePrekeyEvents.publishedAt, found, Option.bind_some,
    RegistrationNativeKemPublicTarget.candidate_read canonical raw packet parsed,
    RegistrationNativePrekeyEvents.publishedPrekey, RegistrationRootInput.candidate, prekey,
    PqxdhEd25519EufCma.parsePrekeyMessage_prekeyMessage]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicDesignation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicDesignation.bundle_mem' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicDesignation.bundle_mem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicDesignation.bundle_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicDesignation.bundle_entry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicDesignation.bundled_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicDesignation.bundled_mem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicDesignation.typed_bundled_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicDesignation.typed_bundled_mem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicDesignation.bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicDesignation.bundle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicDesignation.publishes_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicDesignation.publishes_identity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicDesignation.published_prekey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicDesignation.published_prekey
