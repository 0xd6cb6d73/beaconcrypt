-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlSourcePrefix
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestSchedule
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! Five successful actual registration receipts publicly designate session zero and creation index zero in both record directions. The proof reads only the public transcript, actual decoded response and authenticated published candidate. The concrete finite budget and non-first target positions are the archival positive control parameters. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlDesignation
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

open RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlStep (rawRun)
open RegistrationNativePlatformPublicAdapterInterface (nativeCore nativeCommand)

open RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlSourcePrefix (entries)
open PqxdhDeploymentTranscript
open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (testHandle)
private abbrev Response := PqxdhServerRegistrationPublication.Response

/-- One ordinary warm-up precedes the admitted Test in both traffic directions. -/
def position : Direction → U64
  | .beaconToServer => 2#u64
  | .serverToBeacon => 3#u64

/-- The finite public first-phase budget includes the five honest registration callbacks and the non-first Test. -/
def budget : PqxdhDeploymentInterface.Budget :=
  { coin := 0, create := 1, bundle := 1, accept := 1, build := 1, finish := 1,
    hmac := 0, hash := 0, serverSend := 1, serverRaw := 0,
    beaconSend := 1, beaconRaw := 0, test := 1, fresh := 0 }

/-- The actual public registration transcript, including successful Finish of the same Build response. -/
def completeEntries (edPin : Std.Array U8 32#usize) (serverKid : U64) (raw encoded application : Pqxdh.Bytes) :
    List PqxdhDeploymentInterface.Entry :=
  entries edPin serverKid raw ⟨encoded, 1#u64⟩ ++ [⟨.inl (.inr (.finish 0 encoded)), some application⟩]

private theorem summary (edPin : Std.Array U8 32#usize) (serverKid : U64) (raw encoded application : Pqxdh.Bytes) :
    (summarize (completeEntries edPin serverKid raw encoded application)).owners = [(edPin, serverKid)] ∧
      phase (completeEntries edPin serverKid raw encoded application) 0 = .established := by
  simp [completeEntries, entries, phase, summarize, step, stepCommand, Summary.empty,
    RegistrationNativePlatformPublicAdapterPinArrays.pin, Function.update]

/-- The exact five successful public registration receipts designate the same session and creation index in both directions. -/
theorem designated (sharedTag : RootOutput) (hmac : HmacSha512) (serverKid : U64)
    (edPin : Std.Array U8 32#usize) (raw encoded application : Pqxdh.Bytes)
    (candidate : PqxdhEd25519EufCma.Phase1Candidate) (identity : PqxdhEd25519EufCma.Ed25519PublicKey)
    (keys : PqxdhEd25519EufCma.Phase1KeyTuple) (response : registration.ResponsePacket)
    (candidateRead : candidateOf (RegistrationNativeWire.ledgerCodec wire) raw = some candidate)
    (accepted : acceptedKeys (taggedSetup sharedTag hmac).source.crypto candidate = some (identity, keys))
    (published : publishedPq candidate = some keys.pqKey)
    (read : RegistrationNativeWire.readResponse wire encoded = some response)
    (pin : response.public.identity_key = edPin) (direction : Direction) :
    designate (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire) serverKid
      (completeEntries edPin serverKid raw encoded application) (testHandle direction) = some (0, 0) := by
  let transcript := completeEntries edPin serverKid raw encoded application
  have summaryFields := summary edPin serverKid raw encoded application
  have bundle : bundleOf transcript 0 = some raw := rfl
  have accept : acceptOf transcript 0 = some raw := rfl
  have build : buildOf transcript 0 = some ⟨encoded, 1#u64⟩ := rfl
  have publishedFound : (bundleOf transcript 0).bind (candidateOf (RegistrationNativeWire.ledgerCodec wire)) = some candidate := by
    rw [bundle, Option.bind_some, candidateRead]
  cases direction with
  | serverToBeacon =>
    have link : linkOf transcript 1#u64 = some (0, ⟨encoded, 1#u64⟩) := by
      simp [transcript, completeEntries, entries, linkOf]
    have publishes : Publishes (RegistrationNativeWire.ledgerCodec wire) transcript candidate keys.pqKey 0 :=
      ⟨candidate, publishedFound, rfl, published⟩
    obtain ⟨first, minimal, designated⟩ := designate_peer_complete (taggedSetup sharedTag hmac).source.crypto
      (RegistrationNativeWire.ledgerCodec wire) serverKid 1#u64 transcript 0 ⟨encoded, 1#u64⟩ raw candidate (identity, keys) 0
      link accept candidateRead accepted (by rw [summaryFields.1]; simp only [List.length_cons, List.length_nil, Nat.zero_lt_succ]) publishes
    have zero : first = 0 := Nat.eq_zero_of_le_zero minimal
    simpa only [testHandle, zero] using designated
  | beaconToServer =>
    have ciphertext : ((RegistrationNativeWire.ledgerCodec wire).read2 encoded).bind
        (RegistrationNativeWire.ledgerCodec wire).ciphertext = some response.public.kem_cipher_text := by
      simp only [RegistrationNativeWire.ledgerCodec, read, Option.bind_some]
    have serverIdentity : ((RegistrationNativeWire.ledgerCodec wire).read2 encoded).bind
        (RegistrationNativeWire.ledgerCodec wire).serverIdentity = some edPin := by
      simp only [RegistrationNativeWire.ledgerCodec, read, Option.bind_some, pin]
    have linked : Linked (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire)
        transcript response.public.kem_cipher_text edPin keys.pqKey 0 :=
      ⟨⟨encoded, 1#u64⟩, candidate, (identity, keys), build, ciphertext, serverIdentity,
        by rw [accept, Option.bind_some, candidateRead], accepted, rfl⟩
    obtain ⟨first, minimal, designated⟩ := designate_owner_complete (taggedSetup sharedTag hmac).source.crypto
      (RegistrationNativeWire.ledgerCodec wire) serverKid transcript 0 edPin encoded response.public.kem_cipher_text candidate keys.pqKey 0
      summaryFields.2 (by rw [summaryFields.1]; rfl) (by rfl) ciphertext publishedFound published
      (by simp [transcript, completeEntries, entries, acceptCount]) linked
    have zero : first = 0 := Nat.eq_zero_of_le_zero minimal
    simpa only [testHandle, zero] using designated

/-- The same public designation lies in the concrete finite target domain. -/
theorem finite_designated (sharedTag : RootOutput) (hmac : HmacSha512) (serverKid : U64)
    (edPin : Std.Array U8 32#usize) (raw encoded application : Pqxdh.Bytes)
    (candidate : PqxdhEd25519EufCma.Phase1Candidate) (identity : PqxdhEd25519EufCma.Ed25519PublicKey)
    (keys : PqxdhEd25519EufCma.Phase1KeyTuple) (response : registration.ResponsePacket)
    (candidateRead : candidateOf (RegistrationNativeWire.ledgerCodec wire) raw = some candidate)
    (accepted : acceptedKeys (taggedSetup sharedTag hmac).source.crypto candidate = some (identity, keys))
    (published : publishedPq candidate = some keys.pqKey)
    (read : RegistrationNativeWire.readResponse wire encoded = some response)
    (pin : response.public.identity_key = edPin) (direction : Direction) :
    designateIn (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire) serverKid budget
      (completeEntries edPin serverKid raw encoded application) (testHandle direction) =
        some (⟨0, by decide⟩, ⟨0, by decide⟩) := by
  unfold designateIn
  rw [designated sharedTag hmac serverKid edPin raw encoded application candidate identity keys response candidateRead
    accepted published read pin direction]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlDesignation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlDesignation.position' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlDesignation.position

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlDesignation.budget' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlDesignation.budget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlDesignation.completeEntries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlDesignation.completeEntries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlDesignation.designated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlDesignation.designated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlDesignation.finite_designated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlDesignation.finite_designated
