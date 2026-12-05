-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptBuild
/-! Native steps of the run-level positive control (F-WP47b).

Each registration callback of the maintained logged carrier (the base of the endpoint's clock model) projects to one supported call of the control's typed native implementation on the carrier's native state. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (material platform allocator ed)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (cryptography localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalCrypto originalLocal originalGenerators)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (beaconStandard serverStandard objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture (fixtureTag fixtureHmac)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativeRawAdapter (TypedSpec)
attribute [local instance] material platform allocator ed sealing originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback beaconStandard serverStandard

local notation "controlSource" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "controlConfiguration" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration

variable {n : Nat}

/-- The audited native state below the logged carrier. -/
abbrev AuditState := RegistrationNativePlatformPublicAdapterAuditModel.State n Unit Unit controlSource

/-- One audited typed callback projects to one supported call of the control implementation on the native state. -/
theorem audit_query {α : Type} (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (owned : RegistrationNativeMldsa.Credential controlSource) (query : TypedSpec.Domain) (f : TypedSpec.Range query → α)
    (before : AuditState (n := n)) (result : α × AuditState (n := n))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterTypedAudit.handler
      (RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.actual fixtureTag fixtureHmac created owned)
      (RegistrationNativePlatformPublicAdapterAuditModel.failure owned)) (f <$> (TypedSpec.query query : OracleComp TypedSpec _))).run before)) :
    ∃ typed : TypedSpec.Range query, result.1 = f typed ∧
      ((typed, result.2.1.1), result.2.1.2) ∈ support (((implementation fixtureTag fixtureHmac created owned query).run before.1.1).run before.1.2) := by
  rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at supported
  obtain ⟨audited, call, rfl⟩ := supported
  have erased := RegistrationNativePlatformPublicAdapterTypedAudit.native_program
    (RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.actual fixtureTag fixtureHmac created owned)
    (RegistrationNativePlatformPublicAdapterAuditModel.failure owned) (TypedSpec.query query : OracleComp TypedSpec _) before
  have member : (audited.1, audited.2.1) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.actual fixtureTag fixtureHmac created owned)
      (TypedSpec.query query : OracleComp TypedSpec _)).run before.1) := by
    rw [← erased, support_map]
    exact ⟨audited, by simpa only [simulateQ_spec_query] using call, rfl⟩
  rw [simulateQ_spec_query] at member
  unfold RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.actual at member
  rw [StateT.run, support_map] at member
  obtain ⟨native, nativeCall, same⟩ := member
  refine ⟨audited.1, rfl, ?_⟩
  have first : native.1.1 = audited.1 := congrArg Prod.fst same
  have second : (native.1.2, native.2) = audited.2.1 := congrArg Prod.snd same
  rw [← first, ← second]
  exact nativeCall

/-- The maintained logged carrier of the control at the fixture HMAC. -/
abbrev Base (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (owned : RegistrationNativeMldsa.Credential controlSource) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) (controlConfiguration fixtureHmac) created owned

/-- A public registration callback of the logged carrier is the audited raw adapter of the same native command on the audited native state. -/
theorem public_step (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (owned : RegistrationNativeMldsa.Credential controlSource) (command : RegistrationNativePlatformPublicAdapterInterface.Command)
    (before : Base (n := n) created owned) (result : _ × Base (n := n) created owned)
    (supported : result ∈ support
      (letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
       letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
       letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
       letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
         originalLocal fixtureHmac
       (RegistrationNativePlatformPublicAdapterLoggedJoint.handler (n := n) (controlConfiguration fixtureHmac) created owned
        (.inl (.inr command))).run before)) :
    (result.1, result.2.1.1) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterTypedAudit.handler
      (RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.actual fixtureTag fixtureHmac created owned)
      (RegistrationNativePlatformPublicAdapterAuditModel.failure owned))
      (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire
        (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command)))).run before.1.1) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  have audit : (fun result => (result.1, result.2.1.1)) <$>
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler (n := n) (controlConfiguration fixtureHmac) created owned
        (.inl (.inr command))).run before =
      (RegistrationNativePlatformPublicAdapterAuditLowModel.model (n := n) (controlConfiguration fixtureHmac) created owned
        (.inl (.inr command))).run before.1.1 := by
    have law := RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged.logged_audit fixtureTag fixtureHmac created owned
      (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inl (.inr command))) before
    rw [simulateQ_spec_query, simulateQ_spec_query] at law
    exact law
  have member : (result.1, result.2.1.1) ∈ support ((RegistrationNativePlatformPublicAdapterAuditLowModel.model (n := n)
      (controlConfiguration fixtureHmac) created owned (.inl (.inr command))).run before.1.1) := by
    rw [← audit, support_map]
    exact ⟨result, supported, rfl⟩
  simp only [RegistrationNativePlatformPublicAdapterAuditLowModel.model, QueryImpl.apply_compose,
    RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter,
    simulateQ_spec_query, RegistrationNativePlatformPublicAdapterAuditModel.raw, RegistrationNativeRawAdapter.handler] at member
  rw [← RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged.typed_actual fixtureTag fixtureHmac created owned]
  exact member

/-- A public registration callback whose raw adapter is one typed query followed by a reply projection projects to one supported call of the control implementation on the native state. -/
theorem typed_step (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (owned : RegistrationNativeMldsa.Credential controlSource) (command : RegistrationNativePlatformPublicAdapterInterface.Command)
    (query : TypedSpec.Domain)
    (f : TypedSpec.Range query → RegistrationNativeInterface.Spec.Range (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command)))
    (lowered : RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire
      (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command)) = f <$> (TypedSpec.query query : OracleComp TypedSpec _))
    (before : Base (n := n) created owned) (result : _ × Base (n := n) created owned)
    (supported : result ∈ support
      (letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
       letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
       letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
       letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
         originalLocal fixtureHmac
       (RegistrationNativePlatformPublicAdapterLoggedJoint.handler (n := n) (controlConfiguration fixtureHmac) created owned
        (.inl (.inr command))).run before)) :
    ∃ typed : TypedSpec.Range query, result.1 = f typed ∧
      ((typed, result.2.1.1.1.1), result.2.1.1.1.2) ∈ support
        (((implementation fixtureTag fixtureHmac created owned query).run before.1.1.1.1).run before.1.1.1.2) := by
  have step := public_step created owned command before result supported
  rw [lowered] at step
  exact audit_query created owned query f before.1.1 (result.1, result.2.1.1) step

private theorem message_size : CborSizing.maxMessageSize ≤ Usize.max := by
  cases System.Platform.numBits_eq with
  | inl bits => simp [CborSizing.maxMessageSize, Usize.max, Usize.numBits, UScalarTy.numBits, bits]
  | inr bits => simp [CborSizing.maxMessageSize, Usize.max, Usize.numBits, UScalarTy.numBits, bits]

private theorem one_fits : ([0xff] : Pqxdh.Bytes).length ≤ Usize.max :=
  (by decide : ([0xff] : Pqxdh.Bytes).length ≤ CborSizing.maxMessageSize).trans message_size

private theorem ml_pin (bytes : Std.Array U8 1952#usize) :
    RegistrationNativeWire.parseMldsaPin (TranscriptAuthParts.absSlice bytes.to_slice) = some bytes := by
  unfold RegistrationNativeWire.parseMldsaPin
  have width : (TranscriptAuthParts.absSlice bytes.to_slice).length = 1952 := by
    simp only [TranscriptAuthParts.absSlice, List.length_map, Std.Array.to_slice]
    exact bytes.property
  rw [dite_eq_left width]
  congr 1
  apply Subtype.ext
  exact congrArg (fun value : Slice U8 => value.val) (AdapterPublicConcreteCodecs.input_roundtrip bytes.to_slice)

/-- The plaintext slice of public bytes reads back as the same bytes. -/
theorem plaintext_bytes (bytes : Pqxdh.Bytes) (fits : bytes.length ≤ Usize.max) :
    TranscriptAuthParts.absSlice (RegistrationNativePlatformOrdinarySourceRouting.plaintext bytes fits) = bytes := by
  simp [RegistrationNativePlatformOrdinarySourceRouting.plaintext, TranscriptAuthParts.absSlice, List.map_map, Function.comp_def]

/-- The one-byte control application converts back to itself. -/
theorem application_lowered :
    RegistrationNativeRawAdapter.application (some (TranscriptAuthParts.absSlice
      RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application)) =
      some RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application := by
  have bytes : TranscriptAuthParts.absSlice RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application =
      [0xff] := by decide
  rw [bytes]
  unfold RegistrationNativeRawAdapter.application
  simp only [Option.getD_some]
  rw [dite_eq_left one_fits]
  rfl

/-- Create on array pins is the typed Create of the same pins. -/
theorem create_step (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (owned : RegistrationNativeMldsa.Credential controlSource) (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (before : Base (n := n) created owned) (result : _ × Base (n := n) created owned)
    (supported : result ∈ support
      (letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
       letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
       letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
       letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
         originalLocal fixtureHmac
       (RegistrationNativePlatformPublicAdapterLoggedJoint.handler (n := n) (controlConfiguration fixtureHmac) created owned
        (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run before)) :
    ∃ typed, result.1 = RegistrationNativeRawAdapter.resultOption typed ∧
      ((typed, result.2.1.1.1.1), result.2.1.1.1.2) ∈ support
        (((implementation fixtureTag fixtureHmac created owned (.inr (.create edPin mlPin keyId))).run before.1.1.1.1).run before.1.1.1.2) :=
  typed_step created owned (.create edPin.to_slice mlPin.to_slice keyId) (.inr (.create edPin mlPin keyId)) (fun typed => RegistrationNativeRawAdapter.resultOption typed) (by
    simp only [RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeRawAdapter.adapter,
      RegistrationNativePlatformPublicAdapterPinArrays.pin, ml_pin]) before result supported

/-- Bundle is the typed Bundle of the same owner. -/
theorem bundle_step (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (owned : RegistrationNativeMldsa.Credential controlSource) (owner : Nat)
    (before : Base (n := n) created owned) (result : _ × Base (n := n) created owned)
    (supported : result ∈ support
      (letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
       letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
       letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
       letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
         originalLocal fixtureHmac
       (RegistrationNativePlatformPublicAdapterLoggedJoint.handler (n := n) (controlConfiguration fixtureHmac) created owned
        (.inl (.inr (.bundle owner)))).run before)) :
    ∃ typed, result.1 = RegistrationNativeRawAdapter.resultOption typed ∧
      ((typed, result.2.1.1.1.1), result.2.1.1.1.2) ∈ support
        (((implementation fixtureTag fixtureHmac created owned (.inr (.bundle owner))).run before.1.1.1.1).run before.1.1.1.2) :=
  typed_step created owned (.bundle owner) (.inr (.bundle owner)) (fun typed => RegistrationNativeRawAdapter.resultOption typed) (by
    simp only [RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeRawAdapter.adapter]) before result supported

/-- Accept of plaintext bytes that parse as an Init packet is the typed Accept of that packet. -/
theorem accept_step (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (owned : RegistrationNativeMldsa.Credential controlSource) (raw : Pqxdh.Bytes) (fits : raw.length ≤ Usize.max) (packet : registration.InitPacket)
    (parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = some packet)
    (before : Base (n := n) created owned) (result : _ × Base (n := n) created owned)
    (supported : result ∈ support
      (letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
       letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
       letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
       letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
         originalLocal fixtureHmac
       (RegistrationNativePlatformPublicAdapterLoggedJoint.handler (n := n) (controlConfiguration fixtureHmac) created owned
        (.inl (.inr (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits))))).run before)) :
    ∃ typed, result.1 = RegistrationNativeRawAdapter.resultOption typed ∧
      ((typed, result.2.1.1.1.1), result.2.1.1.1.2) ∈ support
        (((implementation fixtureTag fixtureHmac created owned (.inr (.accept packet))).run before.1.1.1.1).run before.1.1.1.2) :=
  typed_step created owned (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits)) (.inr (.accept packet)) (fun typed => RegistrationNativeRawAdapter.resultOption typed) (by
    simp only [RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeRawAdapter.adapter,
      plaintext_bytes, parsed]) before result supported

/-- Build with the control application is the typed Build with the same application. -/
theorem build_step (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (owned : RegistrationNativeMldsa.Credential controlSource) (session : Nat)
    (before : Base (n := n) created owned) (result : _ × Base (n := n) created owned)
    (supported : result ∈ support
      (letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
       letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
       letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
       letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
         originalLocal fixtureHmac
       (RegistrationNativePlatformPublicAdapterLoggedJoint.handler (n := n) (controlConfiguration fixtureHmac) created owned
        (.inl (.inr (.build session (some RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application))))).run before)) :
    ∃ typed, result.1 = RegistrationNativeRawAdapter.responseOption typed ∧
      ((typed, result.2.1.1.1.1), result.2.1.1.1.2) ∈ support
        (((implementation fixtureTag fixtureHmac created owned (.inr (.build session (some RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application)))).run before.1.1.1.1).run before.1.1.1.2) :=
  typed_step created owned (.build session (some RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application)) (.inr (.build session (some RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application))) (fun typed => RegistrationNativeRawAdapter.responseOption typed) (by
    simp only [RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeRawAdapter.adapter,
      Option.map_some]
    rw [application_lowered]) before result supported

/-- Finish of plaintext bytes is the typed Finish of the parsed response. -/
theorem finish_step (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (owned : RegistrationNativeMldsa.Credential controlSource) (owner : Nat) (raw : Pqxdh.Bytes) (fits : raw.length ≤ Usize.max)
    (before : Base (n := n) created owned) (result : _ × Base (n := n) created owned)
    (supported : result ∈ support
      (letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
       letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
       letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
       letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
         originalLocal fixtureHmac
       (RegistrationNativePlatformPublicAdapterLoggedJoint.handler (n := n) (controlConfiguration fixtureHmac) created owned
        (.inl (.inr (.finish owner (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits))))).run before)) :
    ∃ typed, result.1 = RegistrationNativeRawAdapter.resultOption typed ∧
      ((typed, result.2.1.1.1.1), result.2.1.1.1.2) ∈ support
        (((implementation fixtureTag fixtureHmac created owned (.inr (.finish owner (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire raw)))).run before.1.1.1.1).run before.1.1.1.2) :=
  typed_step created owned (.finish owner (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits)) (.inr (.finish owner (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire raw))) (fun typed => RegistrationNativeRawAdapter.resultOption typed) (by
    simp only [RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeRawAdapter.adapter]
    rw [plaintext_bytes]) before result supported

-- dependency guards

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.AuditState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.AuditState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.audit_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.audit_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.Base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.Base

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.public_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.public_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.typed_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.typed_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.plaintext_bytes' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.plaintext_bytes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.application_lowered' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.application_lowered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.create_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.create_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.bundle_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.bundle_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.accept_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.accept_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.build_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.build_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.finish_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.finish_step

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative
