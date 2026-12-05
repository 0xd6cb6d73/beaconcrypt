-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedPrefix
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFinishCall
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestWarm
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce
/-! The native Server session table along the record reachability fixture (S3b of the live forward-secrecy non-vacuity controls). Every typed callback of the tagged control keeps the length of the Server session table, except a successful Accept, which appends exactly one slot (`length_step`; it uses the existing token-frame lemmas `TokenFrame.quiet`, `TokenFrame.accept`, `TokenChronologyFrame.build_slots` and `TokenOnce.take_length`, which hold for the tagged control because it is the extracted typed runtime with the control's configured leaves). The honest registration prefix from a cold native state issues one Accept, so its session table has at most one slot afterwards (`prefix_length`); Finish and the warm-up sends never accept (`finish_length`, `warm_length`). Hence the native state at the warm-up cut of every supported fixture run has at most one Server session slot (`warm_sessions`). No probability, freshness or secrecy statement is made. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionTable
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativeRawAdapter (TypedSpec resultOption)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core modeEmbed)
open RegistrationNativePlatformPublicAdapterInterface (nativeCore)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (prefixClient)
open RegistrationNativePlatformPublicAdapterLiveDisclosureServerOwnership (image)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration (actual serverLoop beaconLoop)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix (run_query run_last mapped_support
  create_compile bundle_compile build_compile accept_compile)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "Response" => PqxdhServerRegistrationPublication.Response
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "runFrom" => RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.runFrom
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
variable {n : Nat} {A : Type}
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
attribute [local irreducible] RegistrationNativePlatformExtractedExperiment.handler RegistrationNativePlatformSourceAccept.accept
private abbrev Base (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) (Tagged sharedTag hmac) created owned

/-- The tagged control is the extracted typed runtime instantiated with the control's configured leaves. -/
private theorem extracted (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    RegistrationNativePlatformExtractedExperiment.handler (n := n)
      (taggedSetup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire
      RegistrationNativePlatformPublicAdapterRouting.route (Tagged sharedTag hmac).agreement.representation created control owned
      (Tagged sharedTag hmac).keyView (Tagged sharedTag hmac).sealFailure
      (RegistrationNativePlatformExtractedSdkBuildNormal.allocation (Tagged sharedTag hmac).allocateJoin)
      (Tagged sharedTag hmac).reserveRegistration (Tagged sharedTag hmac).reservePeer (Tagged sharedTag hmac).reserveFrame
      (Tagged sharedTag hmac).erased (RegistrationNativePlatformConcreteSource.helper (Tagged sharedTag hmac).reserveFrame)
      (RegistrationNativePlatformConcreteSource.writer (Tagged sharedTag hmac).reservePackets) =
    implementation sharedTag hmac created owned := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  rw [RegistrationNativePlatformExtractedExperiment.handler_source
    (taggedSetup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route (Tagged sharedTag hmac).agreement.representation created control owned
    (Tagged sharedTag hmac).keyView (Tagged sharedTag hmac).sealFailure
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation (Tagged sharedTag hmac).allocateJoin)
    (Tagged sharedTag hmac).reserveRegistration (Tagged sharedTag hmac).reservePeer (Tagged sharedTag hmac).reserveFrame
    (Tagged sharedTag hmac).erased (RegistrationNativePlatformConcreteSource.helper (Tagged sharedTag hmac).reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer (Tagged sharedTag hmac).reservePackets)
    (Tagged sharedTag hmac).sealLength (Tagged sharedTag hmac).openLength
    (Tagged sharedTag hmac).converted (Tagged sharedTag hmac).edFunctional]
  unfold implementation
  rfl

/-- The number of Server session slots a typed callback may add: one for Accept, none otherwise. -/
def weight : TypedSpec.Domain → Nat
  | .inr (.accept _) => 1
  | _ => 0

/-- Every typed callback of the tagged control adds at most its weight to the length of the Server session table. -/
theorem length_step (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (query : TypedSpec.Domain) (before : Native n) (previous : Unit)
    (result : (TypedSpec.Range query × Native n) × Unit)
    (supported : result ∈ support (((implementation sharedTag hmac created owned query).run before).run previous)) :
    result.1.2.server.sessions.length ≤ before.server.sessions.length + weight query := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  rw [← extracted sharedTag hmac created owned] at supported
  have quiet : RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame.Quiet query →
      result.1.2.server.sessions.length ≤ before.server.sessions.length + weight query := fun allowed => by
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame.quiet
      (taggedSetup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire
      RegistrationNativePlatformPublicAdapterRouting.route (Tagged sharedTag hmac).agreement.representation created owned
      (Tagged sharedTag hmac).keyView (Tagged sharedTag hmac).sealFailure
      (RegistrationNativePlatformExtractedSdkBuildNormal.allocation (Tagged sharedTag hmac).allocateJoin)
      (Tagged sharedTag hmac).reserveRegistration (Tagged sharedTag hmac).reservePeer (Tagged sharedTag hmac).reserveFrame
      (Tagged sharedTag hmac).erased (RegistrationNativePlatformConcreteSource.helper (Tagged sharedTag hmac).reserveFrame)
      (RegistrationNativePlatformConcreteSource.writer (Tagged sharedTag hmac).reservePackets)
      (Tagged sharedTag hmac).sealLength (Tagged sharedTag hmac).openLength
      (Tagged sharedTag hmac).converted (Tagged sharedTag hmac).edFunctional query allowed before previous result supported]
    exact Nat.le_add_right _ _
  rcases query with coin | command
  · exact quiet trivial
  · cases command with
    | accept packet =>
      have shape := RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame.accept
        (taggedSetup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire
        RegistrationNativePlatformPublicAdapterRouting.route (Tagged sharedTag hmac).agreement.representation created owned
        (Tagged sharedTag hmac).keyView (Tagged sharedTag hmac).sealFailure
        (RegistrationNativePlatformExtractedSdkBuildNormal.allocation (Tagged sharedTag hmac).allocateJoin)
        (Tagged sharedTag hmac).reserveRegistration (Tagged sharedTag hmac).reservePeer (Tagged sharedTag hmac).reserveFrame
        (Tagged sharedTag hmac).erased (RegistrationNativePlatformConcreteSource.helper (Tagged sharedTag hmac).reserveFrame)
        (RegistrationNativePlatformConcreteSource.writer (Tagged sharedTag hmac).reservePackets)
        (Tagged sharedTag hmac).sealLength (Tagged sharedTag hmac).openLength
        (Tagged sharedTag hmac).converted (Tagged sharedTag hmac).edFunctional packet before previous result supported
      unfold RegistrationNativePlatformSdkAcceptSessions.Shape at shape
      change _ ≤ _ + 1
      split at shape
      · obtain ⟨_, consumed, grown⟩ := shape
        rw [grown, List.length_append, List.length_singleton]
      · rw [shape]
        exact Nat.le_add_right _ _
    | build handle application =>
      have slots := RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyFrame.build_slots
        (taggedSetup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire
        RegistrationNativePlatformPublicAdapterRouting.route (Tagged sharedTag hmac).agreement.representation created owned
        (Tagged sharedTag hmac).keyView (Tagged sharedTag hmac).sealFailure
        (RegistrationNativePlatformExtractedSdkBuildNormal.allocation (Tagged sharedTag hmac).allocateJoin)
        (Tagged sharedTag hmac).reserveRegistration (Tagged sharedTag hmac).reservePeer (Tagged sharedTag hmac).reserveFrame
        (Tagged sharedTag hmac).erased (RegistrationNativePlatformConcreteSource.helper (Tagged sharedTag hmac).reserveFrame)
        (RegistrationNativePlatformConcreteSource.writer (Tagged sharedTag hmac).reservePackets)
        (Tagged sharedTag hmac).sealLength (Tagged sharedTag hmac).openLength
        (Tagged sharedTag hmac).converted (Tagged sharedTag hmac).edFunctional handle application before previous result supported
      rw [slots, RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce.take_length]
      exact Nat.le_add_right _ _
    | _ => exact quiet trivial

/-- Every typed callback of the packed control runtime adds at most its weight to the length of the Server session table. -/
theorem actual_step (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (query : TypedSpec.Domain) (before : Native n × Unit)
    (result : TypedSpec.Range query × (Native n × Unit))
    (supported : result ∈ support ((actual sharedTag hmac created owned query).run before)) :
    result.2.1.server.sessions.length ≤ before.1.server.sessions.length + weight query := by
  simp only [actual, StateT.run, support_map, Set.mem_image] at supported
  obtain ⟨inner, called, rfl⟩ := supported
  exact length_step sharedTag hmac created owned query before.1 before.2 inner called

/-- The Server warm-up send loop keeps the length of the Server session table. -/
theorem server_loop_length (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (kid : U64) (plaintext : Pqxdh.Bytes) (count : Nat)
    (before : Native n × Unit) (result : Option RawCtxSourceSend.Encrypted × (Native n × Unit))
    (supported : result ∈ support ((simulateQ (actual sharedTag hmac created owned) (serverLoop kid plaintext count)).run before)) :
    result.2.1.server.sessions.length ≤ before.1.server.sessions.length := by
  induction count generalizing result with
  | zero =>
    simp only [serverLoop, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst supported
    exact le_refl _
  | succ count ih =>
    simp only [serverLoop, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle, first, second⟩ := supported
    have stepped := actual_step sharedTag hmac created owned (.inr (.serverSend kid plaintext)) middle.2 result second
    have earlier := ih middle first
    have quiet : weight (.inr (.serverSend kid plaintext) : TypedSpec.Domain) = 0 := rfl
    omega

/-- The Beacon warm-up send loop keeps the length of the Server session table. -/
theorem beacon_loop_length (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (index : Nat) (plaintext : Pqxdh.Bytes) (count : Nat)
    (before : Native n × Unit) (result : Option RawCtxSourceSend.Encrypted × (Native n × Unit))
    (supported : result ∈ support ((simulateQ (actual sharedTag hmac created owned) (beaconLoop index plaintext count)).run before)) :
    result.2.1.server.sessions.length ≤ before.1.server.sessions.length := by
  induction count generalizing result with
  | zero =>
    simp only [beaconLoop, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst supported
    exact le_refl _
  | succ count ih =>
    simp only [beaconLoop, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle, first, second⟩ := supported
    have stepped := actual_step sharedTag hmac created owned (.inr (.beaconSend index plaintext)) middle.2 result second
    have earlier := ih middle first
    have quiet : weight (.inr (.beaconSend index plaintext) : TypedSpec.Domain) = 0 := rfl
    omega

/-- Every supported warm-up run of the fixture keeps the length of the Server session table. -/
theorem warm_length (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (ledger : Ledger) (before : Native n) (previous : Unit)
    (result : ((Option RawCtxSourceSend.Encrypted × Ledger) × Native n) × Unit)
    (supported : result ∈ support (runFrom sharedTag hmac created owned bounds ledger
      (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmup direction position) before previous)) :
    result.1.2.server.sessions.length ≤ before.server.sessions.length := by
  have actualSupport : (result.1.1.1, (result.1.2, result.2)) ∈ support
      ((simulateQ (actual sharedTag hmac created owned)
        (RegistrationNativeRawAdapter.compile wire (simulateQ (core .P)
          (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmup direction position)))).run (before, previous)) := by
    rw [← RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.run_typed sharedTag hmac created owned bounds ledger
      (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmup direction position) before previous, support_map]
    exact ⟨result, supported, rfl⟩
  cases direction with
  | serverToBeacon =>
    simp only [RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmup,
      RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.server_compile] at actualSupport
    exact server_loop_length sharedTag hmac created owned _ _ _ (before, previous) _ actualSupport
  | beaconToServer =>
    simp only [RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmup,
      RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.beacon_compile] at actualSupport
    exact beacon_loop_length sharedTag hmac created owned _ _ _ (before, previous) _ actualSupport

private theorem project_create (edPin mlPin : Slice U8) (keyId : U64)
    (reply : RegistrationNativeInterface.Spec.Range (nativeCore (.inr (.create edPin mlPin keyId)))) :
    RegistrationNativeInterface.project .P (.inl (nativeCore (.inr (.create edPin mlPin keyId)))) reply = reply := rfl

private theorem project_bundle (owner : Nat) (reply : RegistrationNativeInterface.Spec.Range (nativeCore (.inr (.bundle owner)))) :
    RegistrationNativeInterface.project .P (.inl (nativeCore (.inr (.bundle owner)))) reply = reply := rfl

private theorem project_accept (raw : Slice U8) (reply : RegistrationNativeInterface.Spec.Range (nativeCore (.inr (.accept raw)))) :
    RegistrationNativeInterface.project .P (.inl (nativeCore (.inr (.accept raw)))) reply = reply := rfl

/-- The honest registration prefix from a cold native state (no Beacon owner, no Server session) leaves at most one Server session slot: Create, Bundle and Build keep the table length and the single Accept adds at most one slot. -/
theorem prefix_length (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (before : Native n) (owners : before.beacons = []) (sessions : before.server.sessions = [])
    (result : ((Option Response × Ledger) × Native n) × Unit)
    (supported : result ∈ support (runFrom sharedTag hmac created owned bounds RegistrationNativeLedger.empty
      (prefixClient edPin mlPin keyId) before ())) :
    result.1.2.server.sessions.length ≤ 1 := by
  unfold prefixClient at supported
  rw [run_query] at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨createdStep, createCall, afterCreate⟩ := supported
  rw [create_compile] at createCall
  obtain ⟨createTyped, createActual, createReply⟩ :=
    mapped_support sharedTag hmac created owned _ _ before () createdStep createCall
  have createLength := length_step sharedTag hmac created owned _ before () _ createActual
  obtain ⟨owner, createdValue, present, fresh, _binding, _publicKey, _createImage⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.create sharedTag hmac created owned
      edPin mlPin keyId before () _ createActual
  have createdZero : createdStep.1.2.server.sessions.length = 0 := by
    have quiet : weight (.inr (.create edPin mlPin keyId) : TypedSpec.Domain) = 0 := rfl
    rw [sessions] at createLength
    simp only [List.length_nil, quiet] at createLength
    omega
  simp only [owners, List.length_nil] at createdValue present
  simp only [createdValue, resultOption] at createReply
  rw [createReply] at afterCreate
  simp only [project_create] at afterCreate
  rw [run_query] at afterCreate
  simp only [mem_support_bind_iff] at afterCreate
  obtain ⟨bundleStep, bundleCall, afterBundle⟩ := afterCreate
  rw [bundle_compile] at bundleCall
  obtain ⟨bundleTyped, bundleActual, bundleReply⟩ :=
    mapped_support sharedTag hmac created owned _ _ createdStep.1.2 createdStep.2 bundleStep bundleCall
  have bundleLength := length_step sharedTag hmac created owned _ createdStep.1.2 createdStep.2 _ bundleActual
  have bundledZero : bundleStep.1.2.server.sessions.length = 0 := by
    have quiet : weight (.inr (.bundle 0) : TypedSpec.Domain) = 0 := rfl
    simp only [createdZero, quiet] at bundleLength
    omega
  obtain ⟨⟨raw, rawReply⟩, _bundleImage⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.bundle sharedTag hmac created owned
      0 owner createdStep.1.2 present fresh createdStep.2 _ bundleActual
  have rawValue : bundleTyped = .ok (some raw) := rawReply
  rw [rawValue] at bundleActual
  obtain ⟨packet, _identity, _keys, decoded, _identityRead, _tupleRead, _length⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.published sharedTag hmac created owned
      0 createdStep.1.2 bundleStep.1.2 createdStep.2 bundleStep.2 raw bundleActual
  simp only [rawValue, resultOption] at bundleReply
  rw [bundleReply] at afterBundle
  simp only [project_bundle] at afterBundle
  by_cases fits : raw.length ≤ Usize.max
  · rw [dite_eq_left fits, run_query] at afterBundle
    simp only [mem_support_bind_iff] at afterBundle
    obtain ⟨acceptStep, acceptCall, afterAccept⟩ := afterBundle
    rw [accept_compile raw fits packet decoded] at acceptCall
    simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at acceptCall
    obtain ⟨⟨⟨acceptTyped, acceptState⟩, acceptPlatform⟩, acceptActual, rfl⟩ := acceptCall
    have acceptLength := length_step sharedTag hmac created owned _ bundleStep.1.2 bundleStep.2 _ acceptActual
    have acceptedOne : acceptState.server.sessions.length ≤ 1 := by
      have counted : weight (.inr (.accept packet) : TypedSpec.Domain) = 1 := rfl
      simp only [bundledZero, counted] at acceptLength
      exact acceptLength
    simp only [project_accept] at afterAccept
    split at afterAccept
    · rw [RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.run_pure] at afterAccept
      simp only [mem_support_pure_iff] at afterAccept
      subst afterAccept
      exact acceptedOne
    · rw [run_last] at afterAccept
      simp only [mem_support_bind_iff, mem_support_pure_iff] at afterAccept
      obtain ⟨buildStep, buildCall, rfl⟩ := afterAccept
      rw [build_compile] at buildCall
      obtain ⟨buildTyped, buildActual, _buildReply⟩ := mapped_support sharedTag hmac created owned _ _ acceptState acceptPlatform
        buildStep buildCall
      have buildLength := length_step sharedTag hmac created owned _ acceptState acceptPlatform _ buildActual
      have quiet : ∀ session, weight (.inr (.build session
        (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload)) : TypedSpec.Domain) = 0 :=
        fun _ => rfl
      simp only [quiet] at buildLength
      exact le_trans buildLength acceptedOne
  · rw [dite_eq_right fits, RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.run_pure] at afterBundle
    simp only [mem_support_pure_iff] at afterBundle
    subst afterBundle
    change bundleStep.1.2.server.sessions.length ≤ 1
    omega

/-- The Server session table at the warm-up cut of the fixture client. Given the sequential client cuts of the record reachability fixture from a cold startup carrier (the registration prefix, the Finish of owner 0 on the prefix response and the warm-up sends; these are the cuts that `RecordReachabilityTestSourceReach.Reached` retains), the native state at the warm-up cut has at most one Server session slot. -/
theorem warm_sessions (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (initial : RegistrationNativeExperiment.Initial n Unit control)
    (start : Base (n := n) sharedTag hmac initial.created initial.credential) (atStart : start.1.1.1 = (initial.state, ()))
    (owners : initial.state.beacons = []) (sessions : initial.state.server.sessions = [])
    (prefixCut : (Option Response × Ledger) × Base (n := n) sharedTag hmac initial.created initial.credential)
    (finished : (Option Pqxdh.Bytes × Ledger) × Base (n := n) sharedTag hmac initial.created initial.credential)
    (warmed : (Option RawCtxSourceSend.Encrypted × Ledger) × Base (n := n) sharedTag hmac initial.created initial.credential)
    (encoded : Pqxdh.Bytes) (fits : encoded.length ≤ Usize.max)
    (prefixSupport : prefixCut ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.runFrom sharedTag hmac
      initial.created initial.credential bounds RegistrationNativeLedger.empty
      (simulateQ (modeEmbed .P) (prefixClient
        (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize initial.public.identity.ed25519)
        initial.public.mldsaPublic initial.public.serverKeyId)) start))
    (finishSupport : finished ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.runFrom sharedTag hmac
      initial.created initial.credential bounds prefixCut.1.2
      (simulateQ (modeEmbed .P) ((Ordinary .P).query (.inr (.finish 0
        (RegistrationNativePlatformOrdinarySourceRouting.plaintext encoded fits))))) prefixCut.2))
    (warmSupport : warmed ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.runFrom sharedTag hmac
      initial.created initial.credential bounds finished.1.2
      (simulateQ (modeEmbed .P) (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmup direction position)) finished.2)) :
    warmed.2.1.1.1.1.server.sessions.length ≤ 1 := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  have prefixNative := RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedPrefix.ordinary_support sharedTag hmac
    initial.created initial.credential bounds RegistrationNativeLedger.empty _ start prefixCut prefixSupport
  rw [congrArg Prod.fst atStart, congrArg Prod.snd atStart] at prefixNative
  have prefixOne := prefix_length sharedTag hmac initial.created initial.credential bounds _ _ _ initial.state owners sessions _
    prefixNative
  obtain ⟨called, finishCall, _finishValue, finishState, _calls⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityTestFinishCall.finish_supported sharedTag hmac initial.created
      initial.credential bounds prefixCut.1.2 encoded fits prefixCut.2 finished finishSupport
  have finishLength := length_step sharedTag hmac initial.created initial.credential _ _ _ _ finishCall
  have quiet : weight (.inr (.finish 0 (RegistrationNativeWire.readResponse wire encoded)) : TypedSpec.Domain) = 0 := rfl
  have warmNative := RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedPrefix.ordinary_support sharedTag hmac
    initial.created initial.credential bounds finished.1.2 _ finished.2 warmed warmSupport
  have warmLength := warm_length sharedTag hmac initial.created initial.credential bounds direction position _ _ _ _ warmNative
  rw [congrArg Prod.fst finishState] at warmLength
  simp only [quiet, Nat.add_zero] at finishLength
  simp only at prefixOne warmLength
  omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionTable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionTable.weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionTable.weight

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionTable.length_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionTable.length_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionTable.actual_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionTable.actual_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionTable.server_loop_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionTable.server_loop_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionTable.beacon_loop_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionTable.beacon_loop_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionTable.warm_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionTable.warm_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionTable.prefix_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionTable.prefix_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionTable.warm_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionTable.warm_sessions
