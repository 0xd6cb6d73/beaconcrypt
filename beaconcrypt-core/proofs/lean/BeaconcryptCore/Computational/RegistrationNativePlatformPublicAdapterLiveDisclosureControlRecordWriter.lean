-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWriter
/-! The control's concrete record and response writers succeed on their actual small payloads, with arbitrary full-width sender/sequence/key identifiers. Serialization remains the literal source codec and dynamic reservation leaf. These local capacity facts do not supply source session reachability or freshness. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordWriter
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveFrame reservePackets)

/-- Small actual record bodies fit the source limit even at full-width wire identifiers. -/
theorem frame_fits (frame : RawCtxReceive.DecodedFrame) (small : frame.payload.length ≤ 100) :
    CborSizing.frameLen frame.sequence.val frame.sender.val frame.payload.length ≤ 33554432 := by
  have sequence := (CborSizing.argumentLen_bounds frame.sequence.val).2
  have sender := (CborSizing.argumentLen_bounds frame.sender.val).2
  have body := (CborSizing.argumentLen_bounds frame.payload.length).2
  simp only [CborSizing.frameLen, CborSizing.byteStringLen]
  omega

/-- The dynamic actual writer returns the complete real CBOR bytes after its successful control reservation. -/
theorem frame_write (frame : RawCtxReceive.DecodedFrame) (small : frame.payload.length ≤ 100) :
    RegistrationNativePlatformOrdinaryWriter.write reserveFrame frame = pure (some (CborTransport.render frame)) := by
  simp only [RegistrationNativePlatformOrdinaryWriter.write, RegistrationNativePlatformOrdinaryWriter.capacity,
    frame_fits frame small, ite_true, reserveFrame, pure_bind]

/-- The literal current signed-response source codec also admits every control ciphertext body. -/
theorem response_fits (view : registration.SignedResponseView) (small : view.application_ciphertext.length ≤ 100) :
    RegistrationSerializerResponseBytes.totalLength (RegistrationNativeSourceEncoders.responseSyntax view) ≤ CborSizing.maxMessageSize := by
  rw [RegistrationSerializerResponseBytes.total_sizing]
  have body := (CborSizing.argumentLen_bounds view.application_ciphertext.length).2
  have key := (CborSizing.argumentLen_bounds view.key_id.val).2
  change 3 + CborSizing.byteStringLen 32 + CborSizing.byteStringLen 32 + CborSizing.byteStringLen 1088 +
    CborSizing.byteStringLen view.application_ciphertext.length + CborSizing.argumentLen view.key_id.val +
    CborSizing.byteStringLen 3309 ≤ 33554432
  norm_num only [CborSizing.byteStringLen, CborSizing.argumentLen] at *
  simp only [ite_false, ite_true] at *
  omega

/-- Literal source response encoding retains the real serializer and returned bytes, with its actual capacity reservation. -/
theorem response_write (view : registration.SignedResponseView) (small : view.application_ciphertext.length ≤ 100) :
    simulateQ (RegistrationNativePlatformConcreteSource.writer reservePackets)
      (AdapterRegistrationWriterRequestExtraction.encodeResponse
        (E := Unit) (m := AdapterRegistrationWriterRequestMonad.Program Unit)
        (RegistrationNativePlatformWriter.responsePacket view)).run =
      pure (.ok (.Some (RegistrationNativeSourceWriterReadback.responseVector view (response_fits view small)))) := by
  obtain ⟨capacity, _size, source⟩ := RegistrationNativePlatformConcreteSource.response_writer reservePackets view (response_fits view small)
  rw [source]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordWriter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordWriter.frame_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordWriter.frame_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordWriter.frame_write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordWriter.frame_write

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordWriter.response_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordWriter.response_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordWriter.response_write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordWriter.response_write
