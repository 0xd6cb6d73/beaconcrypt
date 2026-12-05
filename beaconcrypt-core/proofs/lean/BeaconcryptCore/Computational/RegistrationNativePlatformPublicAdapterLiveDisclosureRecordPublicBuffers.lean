-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLedger
/-! Literal public byte buffers for the original ordinary live-disclosure interface preserve both original observation modes. Finish application bytes remain public in both modes; raw receive plaintext remains public only in mode O. Both test alternatives enter inputs, while an internal fresh-message draw does not. Actual read replies are normalized separately through the successful symbolic read tape. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordPublicBuffers
open RegistrationNativePlatformPublicAdapterLiveDisclosureLedger (Spec)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts (ordinaryInputs number)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

def inputs (mode : PqxdhDeploymentInterface.Mode) : (Spec (source := source) (KemSK := KemSK) mode).Domain → List Pqxdh.Bytes
  | .inl (.inl query) => ordinaryInputs query
  | .inl (.inr (.test _ left right)) => [TranscriptAuthParts.absSlice left,
      TranscriptAuthParts.absSlice right]
  | .inl (.inr (.fresh _ _)) => []
  | .inr _ => []

def outputs : (mode : PqxdhDeploymentInterface.Mode) →
    (query : (Spec (source := source) (KemSK := KemSK) mode).Domain) →
    (Spec (source := source) (KemSK := KemSK) mode).Range query → List Pqxdh.Bytes
  | .O, .inr _, _ => []
  | .O, .inl (.inl (.inl _)), reply => [number reply.val, (number reply.val).reverse]
  | .O, .inl (.inl (.inr (.create _ _ _))), _ => []
  | .O, .inl (.inl (.inr (.bundle _))), reply => reply.toList
  | .O, .inl (.inl (.inr (.accept _))), _ => []
  | .O, .inl (.inl (.inr (.build _ _))), reply => reply.toList.map (·.serialized)
  | .O, .inl (.inl (.inr (.finish _ _))), reply => reply.toList
  | .O, .inl (.inl (.inr (.hmac _ _))), reply => [reply.toList]
  | .O, .inl (.inl (.inr (.hash _))), reply => [reply.toList]
  | .O, .inl (.inl (.inr (.serverSend _ _))), reply => reply.toList.map (·.ciphertext)
  | .O, .inl (.inl (.inr (.serverRaw _))), reply => match reply with | .None => [] | .Some value => [value.plaintext]
  | .O, .inl (.inl (.inr (.beaconSend _ _))), reply => reply.toList.map (·.ciphertext)
  | .O, .inl (.inl (.inr (.beaconRaw _ _))), reply => match reply with | .None => [] | .Some value => [value.plaintext]
  | .O, .inl (.inr _), reply => reply.toList.map (·.ciphertext)
  | .P, .inr _, _ => []
  | .P, .inl (.inl (.inl _)), reply => [number reply.val, (number reply.val).reverse]
  | .P, .inl (.inl (.inr (.create _ _ _))), _ => []
  | .P, .inl (.inl (.inr (.bundle _))), reply => reply.toList
  | .P, .inl (.inl (.inr (.accept _))), _ => []
  | .P, .inl (.inl (.inr (.build _ _))), reply => reply.toList.map (·.serialized)
  | .P, .inl (.inl (.inr (.finish _ _))), reply => reply.toList
  | .P, .inl (.inl (.inr (.hmac _ _))), reply => [reply.toList]
  | .P, .inl (.inl (.inr (.hash _))), reply => [reply.toList]
  | .P, .inl (.inl (.inr (.serverSend _ _))), reply => reply.toList.map (·.ciphertext)
  | .P, .inl (.inl (.inr (.serverRaw _))), _ => []
  | .P, .inl (.inl (.inr (.beaconSend _ _))), reply => reply.toList.map (·.ciphertext)
  | .P, .inl (.inl (.inr (.beaconRaw _ _))), _ => []
  | .P, .inl (.inr _), reply => reply.toList.map (·.ciphertext)

/-- Original mode P Finish exposes the actual application reply, as required by the compatibility profile. -/
theorem finish_public (owner : Nat) (raw : Slice U8) (reply : Option Pqxdh.Bytes) :
    outputs (source := source) (KemSK := KemSK) .P (.inl (.inl (.inr (.finish owner raw)))) reply = reply.toList := rfl

/-- Both public alternatives are included even though only one lower source send executes. -/
theorem test_inputs (mode : PqxdhDeploymentInterface.Mode) (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8) :
    inputs (source := source) (KemSK := KemSK) mode (.inl (.inr (.test handle left right))) =
      [TranscriptAuthParts.absSlice left, TranscriptAuthParts.absSlice right] := rfl

/-- Fresh plaintext generation remains internal; the network input supplies only its requested length. -/
theorem fresh_inputs (mode : PqxdhDeploymentInterface.Mode) (handle : PqxdhDeploymentInterface.Handle) (length : Nat) :
    inputs (source := source) (KemSK := KemSK) mode (.inl (.inr (.fresh handle length))) = [] := rfl

/-- Original mode P raw receive replies add no plaintext buffer. -/
theorem raw_private (raw : Slice U8) (reply : Bool) :
    outputs (source := source) (KemSK := KemSK) .P (.inl (.inl (.inr (.serverRaw raw)))) reply = [] := rfl

/-- Original mode O retains the complete actual raw plaintext output. -/
theorem raw_public (raw : Slice U8) (reply : RawCtxWholeOwner.Decrypted) :
    outputs (source := source) (KemSK := KemSK) .O (.inl (.inl (.inr (.serverRaw raw)))) (.Some reply) = [reply.plaintext] := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordPublicBuffers

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordPublicBuffers.finish_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordPublicBuffers.finish_public

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordPublicBuffers.test_inputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordPublicBuffers.test_inputs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordPublicBuffers.fresh_inputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordPublicBuffers.fresh_inputs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordPublicBuffers.raw_private' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordPublicBuffers.raw_private

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordPublicBuffers.raw_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordPublicBuffers.raw_public
