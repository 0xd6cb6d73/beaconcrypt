-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The original public Create, Bundle and source-decoded Accept calls project their literal typed Rust replies while retaining the same reached native and platform poststates. These operational equalities supply actual parser cuts for the archival positive control. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlRaw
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

private theorem plaintext_bytes (bytes : Pqxdh.Bytes) (fits : bytes.length ≤ Usize.max) :
    TranscriptAuthParts.absSlice (RegistrationNativePlatformOrdinarySourceRouting.plaintext bytes fits) = bytes := by
  simp [RegistrationNativePlatformOrdinarySourceRouting.plaintext, TranscriptAuthParts.absSlice, List.map_map, Function.comp_def]

/-- The original typed callback retains its complete Rust reply and the exact same actual native/platform poststate. -/
noncomputable def typedRun (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (selected : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : Native n) (previous : Unit) :
    ProbComp ((RegistrationNativeRawAdapter.TypedSpec.Range selected × Native n) × Unit) :=
  ((implementation sharedTag hmac created owned selected).run before).run previous

/-- Actual public Create pin parsing only projects the original typed Rust reply, preserving every reached source field. -/
theorem create (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (edPin : Std.Array U8 32#usize)
    (mlPin : Std.Array U8 1952#usize) (serverKid : U64) (before : Native n) (previous : Unit) :
    rawRun sharedTag hmac created owned (nativeCore (.inr (.create edPin.to_slice mlPin.to_slice serverKid))) before previous =
      (fun result => ((RegistrationNativeRawAdapter.resultOption result.1.1, result.1.2), result.2)) <$>
        typedRun sharedTag hmac created owned (.inr (.create edPin mlPin serverKid)) before previous := by
  unfold rawRun typedRun
  simp only [RegistrationNativeRawAdapter.compile, simulateQ_spec_query, nativeCore, nativeCommand,
    RegistrationNativeRawAdapter.adapter, RegistrationNativePlatformPublicAdapterPinArrays.pin, ml_pin]
  simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map]
  rfl

/-- Actual public Bundle only projects its typed Rust reply, preserving the same source poststate and public packet bytes. -/
theorem bundle (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (owner : Nat) (before : Native n) (previous : Unit) :
    rawRun sharedTag hmac created owned (nativeCore (.inr (.bundle owner))) before previous =
      (fun result => ((RegistrationNativeRawAdapter.resultOption result.1.1, result.1.2), result.2)) <$>
        typedRun sharedTag hmac created owned (.inr (.bundle owner)) before previous := by
  unfold rawRun typedRun
  simp only [RegistrationNativeRawAdapter.compile, simulateQ_spec_query, nativeCore, nativeCommand,
    RegistrationNativeRawAdapter.adapter, simulateQ_map, StateT.run_map]
  rfl

/-- Actual source-decoded Bundle bytes make the original public Accept call execute that same typed packet, keeping all reached source fields. -/
theorem accept (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (raw : Pqxdh.Bytes) (fits : raw.length ≤ Usize.max)
    (packet : registration.InitPacket) (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = some packet)
    (before : Native n) (previous : Unit) :
    rawRun sharedTag hmac created owned (nativeCore (.inr (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits)))) before previous =
      (fun result => ((RegistrationNativeRawAdapter.resultOption result.1.1, result.1.2), result.2)) <$>
        typedRun sharedTag hmac created owned (.inr (.accept packet)) before previous := by
  unfold rawRun typedRun
  simp only [RegistrationNativeRawAdapter.compile, simulateQ_spec_query, nativeCore, nativeCommand,
    RegistrationNativeRawAdapter.adapter, plaintext_bytes]
  have read : RegistrationNativeWire.readInit wire raw = some packet := decoded
  rw [read]
  simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlRaw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlRaw.typedRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlRaw.typedRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlRaw.create' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlRaw.create

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlRaw.bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlRaw.bundle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlRaw.accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlRaw.accept
