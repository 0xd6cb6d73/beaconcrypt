-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter
import BeaconcryptCore.Computational.RegistrationNativePlatformBundleEncodingMap
import BeaconcryptCore.Computational.RegistrationNativePlatformExperiment
/-! The exact initialized concrete control reaches the same ordinary source frontend under its unchanged public eligibility observer. This operational rewrite does not yet prove that the event has positive probability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlBundleNormal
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


/-- Lifting each original writer request preserves its entire adaptive free source program. -/
theorem writer_program {n : Nat} {Value : Type}
    (work : OracleComp (AdapterRegistrationWriterRequestMonad.Spec Unit) Value) :
    simulateQ (RegistrationNativePlatformExperiment.writer (n := n) (KemSK := Unit) (source := source)
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)) work =
      StateT.lift (simulateQ (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) work) := by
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
    change ((StateT.lift (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets query) >>= fun value =>
      StateT.lift (simulateQ (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) (next value))) :
      StateT (RegistrationNativeExperiment.State n Unit source) (StateT Unit ProbComp) Value).run before =
      (StateT.lift (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets query >>= fun value =>
        simulateQ (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) (next value))).run before
    simp only [StateT.run_bind, StateT.run_lift,
      bind_assoc, pure_bind]

/-- The concrete source reservation and serializer remain the actual pure successful Init writer inside every common state layer. -/
theorem encoder {n : Nat} (view : registration.InitView) :
    RegistrationNativePlatformGenericBundle.encoderWith
      (m := RegistrationNativePlatformExperiment.M n Unit source (StateT Unit ProbComp))
      (Auxiliary := RegistrationServerRoleBackend.State) (source := source)
      (RegistrationNativePlatformExperiment.writer
        (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)) view =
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
        (RegistrationNativePlatformExperiment.bundleHandler coins setup checks configuration.agreement.representation created source
          (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets))
        (RegistrationNativePlatformGenericBundle.program (n := n) (Auxiliary := RegistrationServerRoleBackend.State) Unit setup source index) =
      RegistrationNativePlatformGenericBundle.liftLegacy
        (RegistrationNativePlatformExperiment.trusted coins setup checks configuration.agreement.representation created source)
        (RegistrationNativeBeaconFrontend.bundle setup source RegistrationNativeConcreteCodec.wire index) := by
  rw [RegistrationNativePlatformGenericBundle.program_evaluate]
  change RegistrationNativePlatformBundleEncodingMap.optional (fun bytes : alloc.vec.Vec U8 => TranscriptAuthParts.absSlice bytes) <$>
    RegistrationNativePlatformGenericBundle.bundle
      (RegistrationNativePlatformExperiment.trusted coins setup checks configuration.agreement.representation created source)
      setup source
      (RegistrationNativePlatformGenericBundle.encoderWith
        (RegistrationNativePlatformExperiment.writer (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets))) index = _
  have encoders : RegistrationNativePlatformGenericBundle.encoderWith
      (m := RegistrationNativePlatformExperiment.M n Unit source (StateT Unit ProbComp))
      (Auxiliary := RegistrationServerRoleBackend.State) (source := source)
      (RegistrationNativePlatformExperiment.writer (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)) =
      (fun view => pure (.ok (.Some (RegistrationNativeSourceWriterReadback.initVector view)))) := by
    funext view
    exact encoder view
  rw [encoders]
  rw [RegistrationNativePlatformBundleEncodingMap.bundle_map]
  change RegistrationNativePlatformGenericBundle.bundle
      (RegistrationNativePlatformExperiment.trusted coins setup checks configuration.agreement.representation created source)
      setup source (fun view => pure (.ok (.Some (TranscriptAuthParts.absSlice
        (RegistrationNativeSourceWriterReadback.initVector view))))) index = _
  have literal : ((fun view : registration.InitView => pure (RustM.ok (.Some (TranscriptAuthParts.absSlice
        (RegistrationNativeSourceWriterReadback.initVector view))))) :
      registration.InitView → RegistrationNativePlatformGenericBundle.M source RegistrationServerRoleBackend.State
        (RegistrationNativePlatformExperiment.M n Unit source (StateT Unit ProbComp))
        (RustM (core.option.Option Pqxdh.Bytes))) =
      (fun view => RegistrationNativePlatformGenericBundle.liftLegacy
        (RegistrationNativePlatformExperiment.trusted coins setup checks configuration.agreement.representation created source)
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
    simulateQ (RegistrationNativePlatformExperiment.trusted coins setup checks configuration.agreement.representation created source) work =
      RegistrationNativePlatformExperiment.liftNative coins
        (simulateQ (RegistrationNativeExperiment.trusted setup checks configuration.agreement.representation created source) work) := by
  exact (RegistrationNativePlatformInterpret.state_simulate coins
    (RegistrationNativeExperiment.trusted setup checks configuration.agreement.representation created source) work).symm

/-- The actual concrete source Bundle is exactly the original native Bundle on the same complete state and coin sequence. -/
theorem bundle {n : Nat} (coins : QueryImpl unifSpec (StateT Unit ProbComp))
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (index : Nat) :
    RegistrationNativePlatformExperiment.bundle (n := n) coins setup checks configuration.agreement.representation created source
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) index =
      RegistrationNativePlatformExperiment.liftNative coins
        (RegistrationNativeExperiment.beacon setup checks configuration.agreement.representation created
          (RegistrationNativeBeaconFrontend.bundle setup source RegistrationNativeConcreteCodec.wire index)) := by
  funext before
  have same := congrArg (fun work => ((work.run before.beacons).run
      (RegistrationWorldAgreementCompiler.erase before.server.world)).run before) (program coins created index)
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

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlBundleNormal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlBundleNormal.writer_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlBundleNormal.writer_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlBundleNormal.encoder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlBundleNormal.encoder

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlBundleNormal.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlBundleNormal.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlBundleNormal.public_reply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlBundleNormal.public_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlBundleNormal.trusted_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlBundleNormal.trusted_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlBundleNormal.bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlBundleNormal.bundle
