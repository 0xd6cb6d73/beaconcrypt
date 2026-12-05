-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilitySource
/-! The exact initialized concrete control reaches the same ordinary source frontend under its unchanged public eligibility observer. This operational rewrite does not yet prove that the event has positive probability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter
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


noncomputable def encodeInit (view : registration.InitView) : StateT Unit ProbComp (RustM (core.option.Option (alloc.vec.Vec U8))) :=
  simulateQ (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    (AdapterRegistrationWriterRequestExtraction.encodeInit (E := Unit) (m := AdapterRegistrationWriterRequestMonad.Program Unit)
      (RegistrationNativePlatformWriter.initPacket view)).run

/-- The actual source writer succeeds under the concrete control reservation and returns its exact source bytes, without expanding its serializer loop. -/
theorem encode_init (view : registration.InitView) :
    encodeInit view = pure (.ok (.Some (RegistrationNativeSourceWriterReadback.initVector view))) := by
  unfold encodeInit
  rw [RegistrationNativePlatformConcreteSource.init_writer]
  change (fun allocation : core.result.Result Unit Unit => RustM.ok (match allocation with
    | .Err _ => core.option.Option.None
    | .Ok _ => .Some (RegistrationNativeSourceWriterReadback.initVector view))) <$>
      (pure (.Ok ()) : StateT Unit ProbComp _) = _
  simp only [map_pure]

/-- Those exact source bytes are the current wire encoder's complete returned Init representation. -/
theorem encoded (view : registration.InitView) :
    RegistrationNativeConcreteCodec.wire.encodeInit view =
      .Some (TranscriptAuthParts.absSlice (RegistrationNativeSourceWriterReadback.initVector view)) := by
  exact RegistrationNativeConcreteCodec.init_bytes view

/-- Actual source writer output decodes to the precise current packet, using the existing source-backed readback theorem. -/
theorem readback (view : registration.InitView) :
    RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire
      (TranscriptAuthParts.absSlice (RegistrationNativeSourceWriterReadback.initVector view)) =
      some (RegistrationNativeWire.initPacket view) :=
  RegistrationNativeConcreteCodec.init_readback view _ (encoded view)

/-- Every current source Init view has its exact public encoded length, including the fixed-width identity, signed keys and post-quantum key fields. -/
theorem encoded_length (view : registration.InitView) :
    (TranscriptAuthParts.absSlice (RegistrationNativeSourceWriterReadback.initVector view)).length = 1490 := by
  change ((134#u8 :: RegistrationSerializerInitBytes.payload (RegistrationNativeSourceEncoders.initSyntax view)).map PqxdhRefinement.absByte).length = 1490
  rw [List.length_map, List.length_cons, RegistrationPublicReadback.init_payload_length _ (RegistrationNativeSourceEncoders.init_shape view)]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter.encode_init' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter.encode_init

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter.encoded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter.encoded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter.readback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter.readback

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter.encoded_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter.encoded_length
