-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthReceipts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighClock
/-! Actual successful public acceptance receipts identify the same historical raw source authentication packet at the returned session handle. Historical preservation uses actual token coverage and source callback freshness, never an equality between ordinals. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthStep
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadDesignation (Receipt rawReceipt nativeReply)
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology (scan empty)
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

local notation "Base" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential
local notation "Auth" => RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.Receipt
local notation "wire" => RegistrationNativeConcreteCodec.wire

noncomputable def Matches (current : Base) (packet : registration.InitPacket) (session : Nat) : Prop :=
  ∃ auth : Auth, (scan current.1.2 empty).tokens session = some auth ∧
    RegistrationNativeWire.readInit wire (TranscriptAuthParts.absSlice auth.packet) = some packet

noncomputable def RawMatchesLog (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
    (raw : Pqxdh.Bytes) (session : Nat) : Prop :=
  ∃ auth : Auth, (scan log empty).tokens session = some auth ∧ TranscriptAuthParts.absSlice auth.packet = raw

noncomputable def RawMatches (current : Base) (raw : Pqxdh.Bytes) (session : Nat) : Prop :=
  RawMatchesLog current.1.2 raw session

/-- A literal successful raw source Accept records that same packet at that same returned session. -/
theorem accepted (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (input : Slice U8) (before after : Base) (session : Nat)
    (prior : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.Invariant configuration created credential before)
    (supported : (some session, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct (.inl (.inr (.accept input)))).run before)) :
    ∃ auth : Auth, (scan after.1.2 empty).tokens session = some auth ∧ auth.packet = input := by
  obtain ⟨actual, receipt, recorded, _command, _opening⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.accepted configuration created credential correct input before after session prior.1 supported
  exact ⟨⟨receipt.root.sourceOrdinal, input, (⟨actual⟩ : peer.ConsumedRegistration)⟩, recorded, rfl⟩

/-- Every subsequent actual source callback preserves that exact accepted packet association after tokens move, including fresh accepts and legacy analysis calls. -/
theorem retained (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before after : Base)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (prior : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.Invariant configuration created credential before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct query).run before))
    (packet : registration.InitPacket) (session : Nat) (matched : Matches configuration created credential before packet session) :
    Matches configuration created credential after packet session := by
  obtain ⟨auth, recorded, parsed⟩ := matched
  refine ⟨auth, ?_, parsed⟩
  exact RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.retained configuration created credential query before.1 after.1 reply empty prior.2
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support configuration created credential correct query before after reply supported).1
    session auth recorded

/-- A new actual successful public receipt decodes the very raw packet stored in its historical Auth entry at its returned session handle. -/
theorem new_match (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.SourceSpec.Range query) (before after : Base)
    (prior : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.Invariant configuration created credential before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct (.inl query)).run before))
    (packet : registration.InitPacket) (session : Nat)
    (newReceipt : rawReceipt wire (RegistrationNativePlatformPublicAdapterInterface.nativeCore query) (nativeReply query reply) = some (.accept packet session)) :
    Matches configuration created credential after packet session := by
  cases query with
  | inl coin => cases newReceipt
  | inr command => cases command with
    | accept input =>
      cases reply with
      | none => cases newReceipt
      | some handle =>
        change (RegistrationNativeWire.readInit wire (TranscriptAuthParts.absSlice input)).map
          (fun decoded => Receipt.accept decoded handle) = some (.accept packet session) at newReceipt
        obtain ⟨decoded, parsed, same⟩ := Option.map_eq_some_iff.mp newReceipt
        obtain ⟨rfl, rfl⟩ := Receipt.accept.inj same
        obtain ⟨auth, recorded, actualPacket⟩ := accepted configuration created credential correct input before after handle prior supported
        exact ⟨auth, recorded, by simpa only [actualPacket] using parsed⟩
    | create _ _ _ | bundle _ => cases reply <;> cases newReceipt
    | build _ _ | finish _ _ | hmac _ _ | hash _ | serverSend _ _ | serverRaw _ | beaconSend _ _ | beaconRaw _ _ => cases newReceipt

/-- The exact historical raw authentication bytes survive every later actual source callback, including consumed tokens and new accepts. -/
theorem raw_retained (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before after : Base)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (prior : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.Invariant configuration created credential before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct query).run before))
    (raw : Pqxdh.Bytes) (session : Nat) (matched : RawMatches configuration created credential before raw session) :
    RawMatches configuration created credential after raw session := by
  obtain ⟨auth, recorded, same⟩ := matched
  refine ⟨auth, ?_, same⟩
  exact RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.retained configuration created credential query before.1 after.1 reply empty prior.2
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support configuration created credential correct query before after reply supported).1
    session auth recorded

/-- A newly successful raw receipt is exactly the packet retained by its actual source Auth at the returned session. -/
theorem new_raw (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.SourceSpec.Range query) (before after : Base)
    (prior : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.Invariant configuration created credential before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct (.inl query)).run before))
    (raw : Pqxdh.Bytes) (session : Nat)
    (newReceipt : RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthReceipts.rawAccept query reply = some (raw, session)) :
    RawMatches configuration created credential after raw session := by
  cases query with
  | inl coin => cases newReceipt
  | inr command => cases command with
    | accept input =>
      cases reply with
      | none => cases newReceipt
      | some handle =>
        change some (TranscriptAuthParts.absSlice input, handle) = some (raw, session) at newReceipt
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj newReceipt)
        obtain ⟨auth, recorded, same⟩ := accepted configuration created credential correct input before after handle prior supported
        exact ⟨auth, recorded, congrArg TranscriptAuthParts.absSlice same⟩
    | create _ _ _ | bundle _ | build _ _ | finish _ _ | hmac _ _ | hash _ | serverSend _ _ | serverRaw _ | beaconSend _ _ | beaconRaw _ _ => cases newReceipt

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthStep.accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthStep.accepted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthStep.retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthStep.retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthStep.new_match' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthStep.new_match

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthStep.raw_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthStep.raw_retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthStep.new_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighAcceptAuthStep.new_raw
