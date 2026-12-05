-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! Appending record sends or secrecy operations preserves the original public registration summary and every public target designation. Source warm-up and sole-Test proofs use this frame while retaining the complete original ledger. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlFrame
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core handler embed modeEmbed)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration (actual serverLoop beaconLoop publicServerLoop publicBeaconLoop)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
variable {n : Nat} {A B : Type}
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativeExperiment.start RegistrationNativePlatformOrdinaryExperiment.run
  RegistrationNativePlatformSourceAccept.accept
local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup



private abbrev Base (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) (Tagged sharedTag hmac) created owned






private abbrev Packet (sharedTag : RootOutput) (hmac : HmacSha512) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
    (taggedSetup sharedTag hmac) (Tagged sharedTag hmac).generator (Tagged sharedTag hmac).view () 0 0#u64 ())}
private abbrev Ready := AdapterServerConstructorInitialized.Ready n Unit Unit control


private abbrev History := RegistrationNativePlatformPublicAdapterLiveDisclosure.History control Unit
private abbrev Value := Option RawCtxSourceSend.Encrypted
private abbrev HighResult (sharedTag : RootOutput) (hmac : HmacSha512) (initial : RegistrationNativeExperiment.Initial n Unit control) :=
  (Value × Ledger) × (Base (n := n) sharedTag hmac initial.created initial.credential × History)
private abbrev Output := RustM ((Value × Ledger) × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects Unit) ×
  (RegistrationNativePlatformSdkReification.Backend n Unit ×
    ((Unit × RegistrationNativePlatformPublicAdapterSourceEvents.Log n Unit Unit Unit) × History))

private abbrev Request := RegistrationNativePlatformPublicAdapterLiveDisclosure.Request

open PqxdhDeploymentTranscript

/-- Record sends and secrecy operations carry no registration transcript receipt. -/
def Quiet (entry : PqxdhDeploymentInterface.Entry) : Prop :=
  match entry.query with
  | .inl (.inr (.create _ _)) | .inl (.inr (.bundle _)) | .inl (.inr (.accept _)) |
    .inl (.inr (.build _ _)) | .inl (.inr (.finish _ _)) => False
  | _ => True

/-- Appending a non-registration entry preserves the public registration summary. -/
theorem summary_append (transcript : List PqxdhDeploymentInterface.Entry)
    (entry : PqxdhDeploymentInterface.Entry) (quiet : Quiet entry) :
    summarize (transcript ++ [entry]) = summarize transcript := by
  rw [summarize_append]
  rcases entry with ⟨query, reply⟩
  cases query with
  | inl core =>
      cases core with
      | inl primitive => rfl
      | inr command => cases command <;> first | contradiction | rfl
  | inr secrecy => rfl

/-- Appending such an entry preserves every public field used by target designation. -/
theorem designation_append (sharedTag : RootOutput) (hmac : HmacSha512) (serverKid : U64)
    (transcript : List PqxdhDeploymentInterface.Entry) (entry : PqxdhDeploymentInterface.Entry)
    (quiet : Quiet entry) (handle : PqxdhDeploymentInterface.Handle) :
    designate (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire)
      serverKid (transcript ++ [entry]) handle =
    designate (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire)
      serverKid transcript handle := by
  have summary := summary_append transcript entry quiet
  have bundle : bundleOf (transcript ++ [entry]) = bundleOf transcript := by
    funext index
    rcases entry with ⟨query, reply⟩
    cases query with
    | inl core =>
        cases core with
        | inl primitive => simp only [bundleOf, List.findSome?_append, List.findSome?_singleton, Option.or_none]
        | inr command => cases command <;> first | contradiction | simp only [bundleOf, List.findSome?_append, List.findSome?_singleton, Option.or_none]
    | inr secrecy => simp only [bundleOf, List.findSome?_append, List.findSome?_singleton, Option.or_none]
  have finish : finishOf (transcript ++ [entry]) = finishOf transcript := by
    funext index
    rcases entry with ⟨query, reply⟩
    cases query with
    | inl core =>
        cases core with
        | inl primitive => simp only [finishOf, List.findSome?_append, List.findSome?_singleton, Option.or_none]
        | inr command => cases command <;> first | contradiction | simp only [finishOf, List.findSome?_append, List.findSome?_singleton, Option.or_none]
    | inr secrecy => simp only [finishOf, List.findSome?_append, List.findSome?_singleton, Option.or_none]
  have accept : acceptOf (transcript ++ [entry]) = acceptOf transcript := by
    funext index
    rcases entry with ⟨query, reply⟩
    cases query with
    | inl core =>
        cases core with
        | inl primitive => simp only [acceptOf, List.findSome?_append, List.findSome?_singleton, Option.or_none]
        | inr command => cases command <;> first | contradiction | simp only [acceptOf, List.findSome?_append, List.findSome?_singleton, Option.or_none]
    | inr secrecy => simp only [acceptOf, List.findSome?_append, List.findSome?_singleton, Option.or_none]
  have build : buildOf (transcript ++ [entry]) = buildOf transcript := by
    funext index
    rcases entry with ⟨query, reply⟩
    cases query with
    | inl core =>
        cases core with
        | inl primitive => simp only [buildOf, List.findSome?_append, List.findSome?_singleton, Option.or_none]
        | inr command => cases command <;> first | contradiction | simp only [buildOf, List.findSome?_append, List.findSome?_singleton, Option.or_none]
    | inr secrecy => simp only [buildOf, List.findSome?_append, List.findSome?_singleton, Option.or_none]
  have link : linkOf (transcript ++ [entry]) = linkOf transcript := by
    funext keyId
    rcases entry with ⟨query, reply⟩
    cases query with
    | inl core =>
        cases core with
        | inl primitive => simp only [linkOf, List.findSome?_append, List.findSome?_singleton, Option.or_none]
        | inr command => cases command <;> first | contradiction | simp only [linkOf, List.findSome?_append, List.findSome?_singleton, Option.or_none]
    | inr secrecy => simp only [linkOf, List.findSome?_append, List.findSome?_singleton, Option.or_none]
  have count : acceptCount (transcript ++ [entry]) = acceptCount transcript := by
    rcases entry with ⟨query, reply⟩
    cases query with
    | inl core =>
        cases core with
        | inl primitive => simp only [acceptCount, List.countP_append, List.countP_cons, List.countP_nil, Bool.false_eq_true, ite_false, Nat.add_zero]
        | inr command => cases command <;> first | contradiction | simp only [acceptCount, List.countP_append, List.countP_cons, List.countP_nil, Bool.false_eq_true, ite_false, Nat.add_zero]
    | inr secrecy => simp only [acceptCount, List.countP_append, List.countP_cons, List.countP_nil, Bool.false_eq_true, ite_false, Nat.add_zero]
  have publishes : Publishes (RegistrationNativeWire.ledgerCodec wire) (transcript ++ [entry]) =
      Publishes (RegistrationNativeWire.ledgerCodec wire) transcript := by
    funext accepted pqKey index
    rw [Publishes, Publishes, bundle]
  have linked : Linked (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire) (transcript ++ [entry]) =
      Linked (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire) transcript := by
    funext ciphertext pin pqKey session
    rw [Linked, Linked, build, accept]
  cases handle with
  | peer keyId =>
      simp only [designate]
      rw [link, accept, publishes, summary]
  | owner index =>
      have phases : phase (transcript ++ [entry]) = phase transcript := by
        funext owner
        simp only [phase, summary]
      simp only [designate]
      rw [phases, summary, finish, bundle, count, linked]

/-- The same public designation frame holds in the original finite budget target domain. -/
theorem designationIn_append (sharedTag : RootOutput) (hmac : HmacSha512) (serverKid : U64)
    (budget : PqxdhDeploymentInterface.Budget) (transcript : List PqxdhDeploymentInterface.Entry)
    (entry : PqxdhDeploymentInterface.Entry) (quiet : Quiet entry) (handle : PqxdhDeploymentInterface.Handle) :
    designateIn (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire)
      serverKid budget (transcript ++ [entry]) handle =
    designateIn (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire)
      serverKid budget transcript handle := by
  unfold designateIn
  rw [designation_append sharedTag hmac serverKid transcript entry quiet handle]

/-- An arbitrary finite suffix of sends and secrecy operations preserves every registration designation. -/
theorem designation_suffix (sharedTag : RootOutput) (hmac : HmacSha512) (serverKid : U64)
    (transcript suffix : List PqxdhDeploymentInterface.Entry) (quiet : ∀ entry ∈ suffix, Quiet entry)
    (handle : PqxdhDeploymentInterface.Handle) :
    designate (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire)
      serverKid (transcript ++ suffix) handle =
    designate (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire)
      serverKid transcript handle := by
  induction suffix generalizing transcript with
  | nil => rw [List.append_nil]
  | cons entry suffix ih =>
      have head : Quiet entry := quiet entry (by simp)
      have tail : ∀ item ∈ suffix, Quiet item := fun item present => quiet item (by simp [present])
      rw [show transcript ++ entry :: suffix = (transcript ++ [entry]) ++ suffix by simp only [List.append_assoc, List.singleton_append]]
      rw [ih (transcript ++ [entry]) tail, designation_append sharedTag hmac serverKid transcript entry head handle]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlFrame.Quiet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlFrame.Quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlFrame.summary_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlFrame.summary_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlFrame.designation_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlFrame.designation_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlFrame.designationIn_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlFrame.designationIn_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlFrame.designation_suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlFrame.designation_suffix
