-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterPinArrays

/-! Source parser normal forms for the concrete four-call control. Every original Rust reply is projected exactly and updates the same public monitor; no callback-success or private target premise is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicQueries
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
open RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
open RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlConfiguration
open RegistrationNativePlatformPublicAdapterInitialPayloadControlStartup
open RegistrationNativePlatformPublicAdapterInitialPayloadControlClient (client)
attribute [local instance] material platform allocator ed cryptography sealing localOperations originalCrypto originalGenerators originalLocal originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.fallback beaconStandard serverStandard


open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor recordOrdinary)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityProgram (ordinary challenge lower)
open RegistrationNativeRawAdapter (TypedSpec resultOption)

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

/-- Both actual fixed-width public pins parse to the same typed constructor inputs; every constructor outcome and monitor receipt is retained. -/
theorem create (wire : RegistrationNativeWire.Wire) (edPin : Std.Array U8 32#usize)
    (mlPin : Std.Array U8 1952#usize) (keyId : U64) (before : Monitor) :
    (ordinary wire (.inr (.create edPin.to_slice mlPin.to_slice keyId))).run before =
      (fun reply => (resultOption reply, recordOrdinary (.inr (.create edPin.to_slice mlPin.to_slice keyId)) (resultOption reply) before)) <$>
        (TypedSpec.query (.inr (.create edPin mlPin keyId)) : OracleComp TypedSpec _) := by
  simp only [ordinary, lower, RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.ordinary,
    StateT.run, simulateQ_map, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery,
    simulateQ_spec_query, QueryImpl.apply_compose,
    RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
    RegistrationNativeRawAdapter.adapter, RegistrationNativePlatformPublicAdapterPinArrays.pin, ml_pin,
    Functor.map_map, RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.recorded,
    RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project,
    RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.applicationReply, List.append_nil]
  rfl

/-- The actual Bundle parser forwards its exact optional bytes into the unchanged public receipt. -/
theorem bundle (wire : RegistrationNativeWire.Wire) (owner : Nat) (before : Monitor) :
    (ordinary wire (.inr (.bundle owner))).run before =
      (fun reply => (resultOption reply, recordOrdinary (.inr (.bundle owner)) (resultOption reply) before)) <$>
        (TypedSpec.query (.inr (.bundle owner)) : OracleComp TypedSpec _) := by
  simp only [ordinary, lower, RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.ordinary,
    StateT.run, simulateQ_map, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery,
    simulateQ_spec_query, QueryImpl.apply_compose,
    RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
    RegistrationNativeRawAdapter.adapter, Functor.map_map,
    RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.recorded,
    RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project,
    RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.applicationReply, List.append_nil]
  rfl

/-- The current reader consumes the literal returned packet; typed Accept failure and its public receipt remain explicit. -/
theorem accept (wire : RegistrationNativeWire.Wire) (raw : Slice U8) (packet : registration.InitPacket)
    (parsed : RegistrationNativeWire.readInit wire (TranscriptAuthParts.absSlice raw) = some packet) (before : Monitor) :
    (ordinary wire (.inr (.accept raw))).run before =
      (fun reply => (resultOption reply, recordOrdinary (.inr (.accept raw)) (resultOption reply) before)) <$>
        (TypedSpec.query (.inr (.accept packet)) : OracleComp TypedSpec _) := by
  simp only [ordinary, lower, RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.ordinary,
    StateT.run, simulateQ_map, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery,
    simulateQ_spec_query, QueryImpl.apply_compose,
    RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
    RegistrationNativeRawAdapter.adapter, parsed, Functor.map_map,
    RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.recorded,
    RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project,
    RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.applicationReply, List.append_nil]
  rfl

/-- The exact current typed challenge parser freezes the available public target before every Rust Build reply. -/
theorem snapshot (wire : RegistrationNativeWire.Wire) (bit : Bool)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (raw : Slice U8) (session : Nat) (left right : Slice U8)
    (admitted : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)
    (result : Option PqxdhServerRegistrationPublication.Response × Monitor)
    (supported : result ∈ support ((challenge wire bit session left right).run
      (RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor.opening edPin mlPin keyId raw session))) :
    result.2.selected = some (RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.target edPin mlPin keyId raw session) := by
  have gate : !(RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor.opening edPin mlPin keyId raw session).selected.isSome ∧
      RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right := ⟨rfl, admitted⟩
  change result ∈ support (simulateQ (lower wire)
    ((RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.challenge bit session left right).run
      (RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor.opening edPin mlPin keyId raw session))) at supported
  have normal : (RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.challenge bit session left right).run
      (RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor.opening edPin mlPin keyId raw session) = (do
        let reply ← RegistrationNativePlatformPublicAdapterLowSpec.publicQuery (.inr (.build session (some (if bit then right else left))))
        pure (reply, {(RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor.opening edPin mlPin keyId raw session) with
          available := Function.update (RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor.opening edPin mlPin keyId raw session).available session false
          selected := some ⟨session, (RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor.opening edPin mlPin keyId raw session).available session,
            (RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor.opening edPin mlPin keyId raw session).transcript⟩
          transcript := (RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor.opening edPin mlPin keyId raw session).transcript ++
            [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right reply]})) := by
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.challenge
    exact ite_eq_left gate
  rw [normal] at supported
  simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨reply, _called, returned⟩ := supported
  have selected := congrArg (fun value => value.2.selected) returned
  simpa [RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor.opening,
    recordOrdinary, RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.availability,
    RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.target,
    RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.entries] using selected

/-- Source parser compilation preserves the unchanged qualifying public-prefix decision through failed or refused source Build outcomes. -/
theorem eligible (wire : RegistrationNativeWire.Wire) (codec : PqxdhServerAuthExperiment.Codec registration.InitPacket registration.ResponsePacket)
    (bit : Bool) (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (raw : Slice U8) (session : Nat) (left right : Slice U8)
    (admitted : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)
    (candidate : PqxdhEd25519EufCma.Phase1Candidate)
    (keys : PqxdhEd25519EufCma.Ed25519PublicKey × PqxdhEd25519EufCma.Phase1KeyTuple)
    (decoded : PqxdhDeploymentTranscript.candidateOf codec (TranscriptAuthParts.absSlice raw) = some candidate)
    (accepted : PqxdhDeploymentTranscript.acceptedKeys crypto candidate = some keys)
    (tuple : PqxdhDeploymentPublishedTuple.candidateTuple candidate = some keys.2)
    (result : Option PqxdhServerRegistrationPublication.Response × Monitor)
    (supported : result ∈ support ((challenge wire bit session left right).run
      (RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor.opening edPin mlPin keyId raw session))) :
    RegistrationNativePlatformPublicAdapterInitialPayloadEvents.eligible crypto codec result.2.selected = true := by
  rw [snapshot wire bit edPin mlPin keyId raw session left right admitted result supported,
    RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCheck.eligible_eq]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.check
    codec edPin mlPin keyId raw session candidate keys decoded accepted tuple

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicQueries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicQueries.create' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicQueries.create

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicQueries.bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicQueries.bundle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicQueries.accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicQueries.accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicQueries.snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicQueries.snapshot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicQueries.eligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicQueries.eligible
