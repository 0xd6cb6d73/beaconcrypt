-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileSeen
/-! Original deterministic initial witnesses identify the protected KEM owner and token at the same public parsed-accept coordinate. Any actual successful historical stopped read therefore contradicts the original structural freshness event. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations]
variable {n :Nat} {KemSK P R A :Type}
variable {I E Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)

variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source)
local notation "Knowledge" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.State (n := n) configuration created credential

local notation "High" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential
local notation "State" => Knowledge × Bool
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)


local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential
local notation "Receipts" => List (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.Receipt source KemSK)

local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation
  (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
local notation "actualSide" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.side setup checks rootImplementation

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations]
  [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers in
/-- The original parsed accept and encapsulation-key selector give the same decodable token session fact. -/
theorem parsed_of_encapsulation (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (entries : List PqxdhDeploymentInterface.Entry) (session ordinal : Nat)
    (key : PqxdhKemIndCca.MlKem768PublicKey)
    (parsed : RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire entries session = some ordinal)
    (encapsulation : RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto (RegistrationNativeWire.ledgerCodec wire)
      entries session = some key) :
    RegistrationNativePlatformPublicAdapterLiveFsStopRule.parsedSession wire entries session ordinal = true := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsStopRule.parsedSession, parsed, decide_true, Bool.true_and]
  simp only [RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at encapsulation
  obtain ⟨raw, rawFound, accepted, candidateFound, _⟩ := encapsulation
  simp only [PqxdhDeploymentTranscript.candidateOf, PqxdhRegistrationJointRawSignatures.candidate,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at candidateFound
  obtain ⟨reader, readFound, _⟩ := candidateFound
  simp only [rawFound, Option.bind_some]
  simp only [RegistrationNativeWire.ledgerCodec] at readFound
  rw [readFound]
  rfl

local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A successful historical protected disclosure contradicts the original initial freshness of the same deterministic target. -/
theorem witnessed_not_fresh (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (before : Knowledge) (keptPrefix : SelectedPrefix configuration created credential before)
    (w : RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Witness budget)
    (found : RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode crypto canonical budget
      before.1.2.1.initial before.1.2.1.clock before.1.1.1.2 = some w)
    (coordinates : w.session = target)
    (fresh : RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.InitialFresh w before.1.2.1.history)
    (witnessed : Witnessed configuration created credential target before) : False := by
  let decoded := Classical.choice (RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode_receipt
    crypto canonical budget before.1.2.1.initial before.1.2.1.clock before.1.1.1.2 w found)
  obtain ⟨entry, member, returned, stopped⟩ := witnessed
  have allowed := fresh.1 entry member returned
  change entry.2.1 ≠ .beacon w.owner .kem ∧ ∀ t ∈ [w.token], entry.2.1 ≠ .tokenRoot t ∧ entry.2.1 ≠ .tokenInput t at allowed
  have frozenParsed := parsed_of_encapsulation crypto.crypto canonical
    (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix decoded.dispatch.publicBefore)
    w.token w.session.1.val decoded.publicKey decoded.parsed decoded.encapsulation
  have grows : RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix decoded.dispatch.publicBefore <+:
      RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.1.2.1.initial.transcript := by
    obtain ⟨later, same⟩ := keptPrefix decoded.dispatch decoded.selected
    refine ⟨RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix later, ?_⟩
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix, List.filterMap_append] using
      congrArg RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix same
  have finalParsed := RegistrationNativePlatformPublicAdapterLiveFsStopRule.parsedSession_prefix canonical _ _ w.token w.session.1.val grows frozenParsed
  rw [coordinates] at finalParsed
  rcases entry with ⟨position, request, reply⟩
  dsimp only at allowed stopped
  cases request with
  | beacon index field =>
    cases field with
    | prekey => simp [RegistrationNativePlatformPublicAdapterLiveFsStopRule.stableStop] at stopped
    | oneTime => simp [RegistrationNativePlatformPublicAdapterLiveFsStopRule.stableStop] at stopped
    | kem =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsStopRule.stableStop, decide_eq_true_eq] at stopped
      exact allowed.1 (by rw [decoded.owner, coordinates, stopped])
  | tokenRoot handle =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsStopRule.stableStop] at stopped
    have same := RegistrationNativePlatformPublicAdapterLiveFsStopRule.parsedSession_unique canonical _ handle w.token target.1.val stopped finalParsed
    exact (allowed.2 w.token (List.mem_singleton_self _)).1 (by rw [same])
  | tokenInput handle =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsStopRule.stableStop] at stopped
    have same := RegistrationNativePlatformPublicAdapterLiveFsStopRule.parsedSession_unique canonical _ handle w.token target.1.val stopped finalParsed
    exact (allowed.2 w.token (List.mem_singleton_self _)).2 (by rw [same])
  | identity _ => simp [RegistrationNativePlatformPublicAdapterLiveFsStopRule.stableStop] at stopped
  | mldsa _ => simp [RegistrationNativePlatformPublicAdapterLiveFsStopRule.stableStop] at stopped
  | sendChain _ => simp [RegistrationNativePlatformPublicAdapterLiveFsStopRule.stableStop] at stopped
  | receiveChain _ => simp [RegistrationNativePlatformPublicAdapterLiveFsStopRule.stableStop] at stopped
  | skipped _ _ => simp [RegistrationNativePlatformPublicAdapterLiveFsStopRule.stableStop] at stopped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.parsed_of_encapsulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.parsed_of_encapsulation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.witnessed_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.witnessed_not_fresh
