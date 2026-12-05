-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBundleSupport
import BeaconcryptCore.Computational.RegistrationNativeConcreteTuplePublication
/-! The original free successful Init controller publishes the same three unsigned key payloads in its actual byte encoder. Existing readback aligns the source receipts; no signature uniqueness, key injectivity, byte inequality or alternate packet is assumed. The actual concrete wire will discharge the readback contract internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open PqxdhEd25519EufCma

private theorem written_packets_same (wire : RegistrationNativeWire.Wire)
    (readback : RegistrationNativeWire.InitReadBack wire) (left right : registration.InitView) (raw : Pqxdh.Bytes)
    (first : wire.encodeInit left = .Some raw) (second : wire.encodeInit right = .Some raw) :
    RegistrationNativeWire.initPacket left = RegistrationNativeWire.initPacket right :=
  Option.some.inj ((readback left raw first).symm.trans (readback right raw second))

private theorem drop_positive_bound {bytes tail : List UInt8} {removed : Nat}
    (receipt : bytes.drop removed = tail) (positive : 0 < tail.length) : removed ≤ bytes.length :=
  Nat.le_of_lt (Nat.sub_pos_iff_lt.mp
    (((List.length_drop : (bytes.drop removed).length = bytes.length - removed).symm.trans (congrArg List.length receipt)).symm ▸ positive))

/-- The actual pure byte publication retains its original unsigned prekey, one-time key and KEM key tuple. -/
theorem begin_tuple_bytes (wire : RegistrationNativeWire.Wire)
    (readback : RegistrationNativeWire.InitReadBack wire)
    (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs) (coins : pqxdh.BeaconCoins)
    (pin : session.ServerAuthenticationPin) (published : registration.PublishedBeaconInit Pqxdh.Bytes)
    (supported : .ok (.Ok published) ∈ support
      (RegistrationBeaconInitExecutor.begin wire.encodeInit control inputs coins pin)) :
    (PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec wire)
      published.encoded).bind PqxdhDeploymentPublishedTuple.candidateTuple =
      some ⟨PqxdhPhase2InputBytes.word inputs.prekey_public_key,
        PqxdhPhase2InputBytes.word coins.one_time_public_key, RegistrationRootInput.pqKey inputs.pq_public_key⟩ := by
  obtain ⟨pre, preWritten, prePayload⟩ := RegistrationNativePrekeyPublication.begin_key
    wire.encodeInit control inputs coins pin published supported
  obtain ⟨one, oneWritten, onePayload⟩ := RegistrationNativeOneTimePublication.begin_key
    wire.encodeInit control inputs coins pin published supported
  obtain ⟨pq, pqWritten, pqPayload⟩ := RegistrationNativeKemPublication.begin_key
    wire.encodeInit control inputs coins pin published supported
  have oneSame := written_packets_same wire readback pre one published.encoded preWritten oneWritten
  have pqSame := written_packets_same wire readback pre pq published.encoded preWritten pqWritten
  have oneTail : (absBytes pre.fields.one_time_key).drop 64 =
      oneTimeMessage (PqxdhPhase2InputBytes.word coins.one_time_public_key) :=
    (congrArg (fun key => (absBytes key).drop 64)
      (congrArg (fun packet => packet.one_time_key) oneSame)).trans onePayload
  have pqTail : (absBytes pre.fields.pq_key).drop 64 =
      pqMessage (RegistrationRootInput.pqKey inputs.pq_public_key) :=
    (congrArg (fun key => (absBytes key).drop 64)
      (congrArg (fun packet => packet.pq_key) pqSame)).trans pqPayload
  simp only [PqxdhDeploymentTranscript.candidateOf, PqxdhRegistrationJointRawSignatures.candidate,
    RegistrationNativeWire.ledgerCodec, readback pre published.encoded preWritten,
    Option.bind_eq_bind, Option.bind_some, RegistrationNativeWire.initPacket, Option.pure_def]
  simp only [PqxdhDeploymentPublishedTuple.candidateTuple, splitAttachedSignature]
  have preLong : 64 ≤ (absBytes pre.fields.pre_key).length :=
    drop_positive_bound prePayload (by simp)
  have oneLong : 64 ≤ (absBytes pre.fields.one_time_key).length :=
    drop_positive_bound oneTail (by simp)
  have pqLong : 64 ≤ (absBytes pre.fields.pq_key).length :=
    drop_positive_bound pqTail (by simp)
  rw [dite_eq_left preLong, dite_eq_left oneLong, dite_eq_left pqLong]
  simp only [Option.bind_eq_bind]
  change (do
    let prekey ← parsePrekeyMessage ((absBytes pre.fields.pre_key).drop 64)
    let oneTime ← parseOneTimeMessage ((absBytes pre.fields.one_time_key).drop 64)
    let pqKey ← parsePqMessage ((absBytes pre.fields.pq_key).drop 64)
    pure (Phase1KeyTuple.mk prekey oneTime pqKey)) = _
  rw [prePayload, oneTail, pqTail]
  simp


/-- The actual concrete byte encoder discharges its own readback law and retains the exact original unsigned key tuple. -/
theorem concrete_begin_tuple (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs)
    (coins : pqxdh.BeaconCoins) (pin : session.ServerAuthenticationPin)
    (published : registration.PublishedBeaconInit Pqxdh.Bytes)
    (supported : .ok (.Ok published) ∈ support
      (RegistrationBeaconInitExecutor.begin RegistrationNativeConcreteCodec.wire.encodeInit control inputs coins pin)) :
    (PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
      published.encoded).bind PqxdhDeploymentPublishedTuple.candidateTuple =
      some ⟨PqxdhPhase2InputBytes.word inputs.prekey_public_key,
        PqxdhPhase2InputBytes.word coins.one_time_public_key, RegistrationRootInput.pqKey inputs.pq_public_key⟩ :=
  begin_tuple_bytes RegistrationNativeConcreteCodec.wire
    (fun view raw written => RegistrationNativeConcreteCodec.init_readback view raw written)
    control inputs coins pin published supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.begin_tuple_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.begin_tuple_bytes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.concrete_begin_tuple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.concrete_begin_tuple
