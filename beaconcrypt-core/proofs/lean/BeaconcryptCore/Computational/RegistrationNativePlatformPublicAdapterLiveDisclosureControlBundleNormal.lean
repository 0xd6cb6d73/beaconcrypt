-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup
import BeaconcryptCore.Computational.RegistrationNativePlatformBundleEncodingMap
import BeaconcryptCore.Computational.RegistrationNativePlatformExperiment
/-! The stronger live-disclosure control retains the actual complete source Bundle writer and the same native/platform/World state. Its successful public packet is the literal current serializer output; no initialized freshness or secrecy conclusion is asserted. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
attribute [local instance] material platform allocator ed sealing originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback beaconStandard serverStandard
variable (hmac : HmacSha512)
attribute [local irreducible] PqxdhJointGapDh.sampleScalar


/-- This is the exact successful packet reservation supplied by the new control configuration. -/
def reservePackets (_ : Usize) : StateT Unit ProbComp (core.result.Result Unit Unit) := pure (.Ok ())

/-- The literal reservation used in this source rewrite is the actual new configuration's packet allocator. -/
theorem configured_reserve :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    (configuration hmac).reservePackets = reservePackets := rfl

/-- The native root representation is the actual new configuration's primitive representation. -/
theorem configured_representation :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    (configuration hmac).agreement.representation = representation hmac := rfl

/-- Lifting each original writer request preserves its entire adaptive free source program. -/
theorem writer_program {n : Nat} {Value : Type}
    (work : OracleComp (AdapterRegistrationWriterRequestMonad.Spec Unit) Value) :
    simulateQ (RegistrationNativePlatformExperiment.writer (n := n) (KemSK := Unit) (source := source)
      (RegistrationNativePlatformConcreteSource.writer reservePackets)) work =
      StateT.lift (simulateQ (RegistrationNativePlatformConcreteSource.writer reservePackets) work) := by
  induction work using OracleComp.inductionOn with
  | pure value =>
    simp only [simulateQ_pure]
    funext before
    change (pure value : StateT (RegistrationNativeExperiment.State n Unit source) (StateT Unit ProbComp) Value).run before =
      (StateT.lift (pure value)).run before
    simp only [StateT.run_lift, StateT.run_pure, pure_bind]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, ih]
    funext before
    change ((StateT.lift (RegistrationNativePlatformConcreteSource.writer reservePackets query) >>= fun value =>
      StateT.lift (simulateQ (RegistrationNativePlatformConcreteSource.writer reservePackets) (next value))) :
      StateT (RegistrationNativeExperiment.State n Unit source) (StateT Unit ProbComp) Value).run before =
      (StateT.lift (RegistrationNativePlatformConcreteSource.writer reservePackets query >>= fun value =>
        simulateQ (RegistrationNativePlatformConcreteSource.writer reservePackets) (next value))).run before
    simp only [StateT.run_bind, StateT.run_lift,
      bind_assoc, pure_bind]

/-- The concrete source reservation and serializer remain the actual pure successful Init writer inside every common state layer. -/
theorem encoder {n : Nat} (view : registration.InitView) :
    RegistrationNativePlatformGenericBundle.encoderWith
      (m := RegistrationNativePlatformExperiment.M n Unit source (StateT Unit ProbComp))
      (Auxiliary := RegistrationServerRoleBackend.State) (source := source)
      (RegistrationNativePlatformExperiment.writer
        (RegistrationNativePlatformConcreteSource.writer reservePackets)) view =
      pure (.ok (.Some (RegistrationNativeSourceWriterReadback.initVector view))) := by
  unfold RegistrationNativePlatformGenericBundle.encoderWith
  rw [writer_program]
  change StateT.lift (StateT.lift (StateT.lift
    (RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter.encodeInit view))) = _
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter.encode_init]
  rfl

/-- The actual source Bundle and concrete writer, with successful bytes converted only at the public boundary, are the same full native Bundle under the common interpreter. -/
theorem program {n : Nat} (coins : QueryImpl unifSpec (StateT Unit ProbComp))
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (index : Nat) :
    RegistrationNativePlatformBundleEncodingMap.optional (fun bytes : alloc.vec.Vec U8 => TranscriptAuthParts.absSlice bytes) <$>
      RegistrationNativePlatformGenericBundle.evaluate
        (RegistrationNativePlatformExperiment.bundleHandler coins (setup hmac) checks (representation hmac) created source
          (RegistrationNativePlatformConcreteSource.writer reservePackets))
        (RegistrationNativePlatformGenericBundle.program (n := n) (Auxiliary := RegistrationServerRoleBackend.State) Unit (setup hmac) source index) =
      RegistrationNativePlatformGenericBundle.liftLegacy
        (RegistrationNativePlatformExperiment.trusted coins (setup hmac) checks (representation hmac) created source)
        (RegistrationNativeBeaconFrontend.bundle (setup hmac) source RegistrationNativeConcreteCodec.wire index) := by
  rw [RegistrationNativePlatformGenericBundle.program_evaluate]
  change RegistrationNativePlatformBundleEncodingMap.optional (fun bytes : alloc.vec.Vec U8 => TranscriptAuthParts.absSlice bytes) <$>
    RegistrationNativePlatformGenericBundle.bundle
      (RegistrationNativePlatformExperiment.trusted coins (setup hmac) checks (representation hmac) created source)
      (setup hmac) source
      (RegistrationNativePlatformGenericBundle.encoderWith
        (RegistrationNativePlatformExperiment.writer (RegistrationNativePlatformConcreteSource.writer reservePackets))) index = _
  have encoders : RegistrationNativePlatformGenericBundle.encoderWith
      (m := RegistrationNativePlatformExperiment.M n Unit source (StateT Unit ProbComp))
      (Auxiliary := RegistrationServerRoleBackend.State) (source := source)
      (RegistrationNativePlatformExperiment.writer (RegistrationNativePlatformConcreteSource.writer reservePackets)) =
      (fun view => pure (.ok (.Some (RegistrationNativeSourceWriterReadback.initVector view)))) := by
    funext view
    exact encoder view
  rw [encoders]
  rw [RegistrationNativePlatformBundleEncodingMap.bundle_map]
  change RegistrationNativePlatformGenericBundle.bundle
      (RegistrationNativePlatformExperiment.trusted coins (setup hmac) checks (representation hmac) created source)
      (setup hmac) source (fun view => pure (.ok (.Some (TranscriptAuthParts.absSlice
        (RegistrationNativeSourceWriterReadback.initVector view))))) index = _
  have literal : ((fun view : registration.InitView => pure (RustM.ok (.Some (TranscriptAuthParts.absSlice
        (RegistrationNativeSourceWriterReadback.initVector view))))) :
      registration.InitView → RegistrationNativePlatformGenericBundle.M source RegistrationServerRoleBackend.State
        (RegistrationNativePlatformExperiment.M n Unit source (StateT Unit ProbComp))
        (RustM (core.option.Option Pqxdh.Bytes))) =
      (fun view => RegistrationNativePlatformGenericBundle.liftLegacy
        (RegistrationNativePlatformExperiment.trusted coins (setup hmac) checks (representation hmac) created source)
        (pure (.ok (RegistrationNativeConcreteCodec.wire.encodeInit view)))) := by
    funext view
    rw [RegistrationNativePlatformGenericBundle.liftLegacy_pure,
      RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter.encoded]
  rw [literal, ← RegistrationNativePlatformBundleEncodingMap.bundle_lift,
    RegistrationNativePlatformBundle.bundle_pure]

theorem public_reply (value : RustM (Option (alloc.vec.Vec U8))) :
    (do let optional ← value; .ok (optional.map TranscriptAuthParts.absSlice)) =
      RegistrationNativePlatformBundleEncodingMap.optional (fun bytes : alloc.vec.Vec U8 => TranscriptAuthParts.absSlice bytes) value := by
  cases value <;> rfl

/-- Every original native primitive coin is interpreted by the same actual common coin handler. -/
theorem trusted_program {n : Nat} {Value : Type} (coins : QueryImpl unifSpec (StateT Unit ProbComp))
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n Unit) Value) :
    simulateQ (RegistrationNativePlatformExperiment.trusted coins (setup hmac) checks (representation hmac) created source) work =
      RegistrationNativePlatformExperiment.liftNative coins
        (simulateQ (RegistrationNativeExperiment.trusted (setup hmac) checks (representation hmac) created source) work) := by
  exact (RegistrationNativePlatformInterpret.state_simulate coins
    (RegistrationNativeExperiment.trusted (setup hmac) checks (representation hmac) created source) work).symm

/-- The actual concrete source Bundle is exactly the original native Bundle on the same complete state and coin sequence. -/
theorem bundle {n : Nat} (coins : QueryImpl unifSpec (StateT Unit ProbComp))
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (index : Nat) :
    RegistrationNativePlatformExperiment.bundle (n := n) coins (setup hmac) checks (representation hmac) created source
      (RegistrationNativePlatformConcreteSource.writer reservePackets) index =
      RegistrationNativePlatformExperiment.liftNative coins
        (RegistrationNativeExperiment.beacon (setup hmac) checks (representation hmac) created
          (RegistrationNativeBeaconFrontend.bundle (setup hmac) source RegistrationNativeConcreteCodec.wire index)) := by
  funext before
  have same := congrArg (fun work => ((work.run before.beacons).run
      (RegistrationWorldAgreementCompiler.erase before.server.world)).run before) (program hmac coins created index)
  simp only [StateT.run_map] at same
  simp only [StateT.run, RegistrationNativePlatformGenericBundle.evaluate,
    RegistrationNativePlatformGenericBundle.liftLegacy] at same
  rw [trusted_program] at same
  unfold RegistrationNativePlatformExperiment.liftNative at same
  simp only [StateT.run] at same
  unfold RegistrationNativePlatformExperiment.bundle RegistrationNativePlatformExperiment.liftNative
    RegistrationNativeExperiment.beacon
  simp only [StateT.run, bind_pure_comp, simulateQ_map]
  rw [← same, Functor.map_map]
  apply congrArg (fun consume => consume <$> _)
  funext packet
  dsimp only
  rw [public_reply]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal.writer_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal.writer_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal.encoder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal.encoder
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal.program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal.public_reply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal.public_reply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal.trusted_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal.trusted_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal.bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal.bundle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal.configured_reserve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal.configured_reserve
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal.configured_representation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal.configured_representation
