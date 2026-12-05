-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalFinishNeutral
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFinishLoggedPhysical
/-! The actual complete source Finish preserves the original Build opening/authentication capture under its internal stages. All original physical outcomes, owner phases and effects remain; only outer source openings/closings can alter the capture fold. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationFinish
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterStore (Store)
open RegistrationNativePlatformSdkReification (Backend)
open RegistrationNativePlatformPublicAdapterSourceTrace (Stage)
variable {n :Nat} {I KemSK P E R Error Log :Type} {base :OracleSpec I} {mlSource :RegistrationNativeMldsa.Source}
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations] [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=mlSource) setup checks)
local notation "coins"=>RegistrationNativePlatformMldsaProgram.coins
local notation "writer"=>RegistrationNativePlatformConcreteSource.writer configuration.reservePackets
local notation "PhysicalM"=>StateT (Backend n KemSK) (StateT P ProbComp)


variable (seed : RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.State)
local notation "fold" => (fun log => RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan log seed)
local notation "SourceLog" => RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P

omit [FrameDispatchFallback.Operations] in
theorem body (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (self : beaconcrypt_public_wrapper.beacon.Beacon) (input : Slice U8)
    (before : Backend n KemSK × (P × SourceLog)) :
    (fun result => (((result.1.1, result.1.2), result.2.1), fold result.2.2)) <$>
      RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.body configuration created
        RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage self input before =
    (fun result => (result, fold before.2.2)) <$>
      ((RegistrationNativePlatformSdkFinishPhysicalBody.body (n := n) (source := mlSource) coins setup checks
        configuration.agreement.representation created configuration.erased configuration.parseEd configuration.verifyEd writer self input).run before.1).run before.2.1 := by
  let : CryptoOperations (RustT PhysicalM) := RegistrationNativePlatformPublicAdapterUniformObserver.operations
    (RegistrationNativePlatformSdkFinishSampling.uniformP coins) originalCrypto
  have folded := RegistrationNativePlatformPublicAdapterArchivalFinishNeutral.program (m := PhysicalM)
    setup RegistrationNativeConcreteCodec.wire
    (RegistrationNativePlatformSdkFinishPhysicalBody.trusted coins setup checks configuration.agreement.representation created)
    RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage fold
    (fun previous stage => by
      rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan_append]
      rfl)
    configuration.view (RegistrationNativePlatformSdkFinishPhysicalBody.model (n := n) coins setup configuration.view
      (RegistrationNativePlatformPublicAdapterConfiguration.common configuration)) self input before.2.2
  have observed := congrArg (fun action => (action.run before.1).run before.2.1) folded
  have mapped := congrArg (fun action =>
    (fun result => (((result.1.1.1, result.1.2), result.2), result.1.1.2)) <$> action) observed
  have actual := RegistrationNativePlatformSdkFinishPhysicalBody.body_source (P := P) (n := n) coins setup checks
    configuration.agreement.representation created configuration.erased configuration.parseEd configuration.verifyEd writer
    configuration.initial configuration.view (RegistrationNativePlatformPublicAdapterConfiguration.common configuration) self input
  have logged := RegistrationNativePlatformPublicAdapterFinishSourceObservedProgram.source (m := PhysicalM)
    (Log := RegistrationNativePlatformPublicAdapterSourceEvents.Event n KemSK R P)
    setup RegistrationNativeConcreteCodec.wire
    (RegistrationNativePlatformSdkFinishPhysicalBody.trusted coins setup checks configuration.agreement.representation created)
    RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage configuration.view
    (RegistrationNativePlatformSdkFinishPhysicalBody.model (n := n) coins setup configuration.view
      (RegistrationNativePlatformPublicAdapterConfiguration.common configuration)) configuration.erased
    (fun input => StateT.lift (configuration.parseEd input))
    (fun input key => StateT.lift (configuration.verifyEd input key))
    (fun query => StateT.lift (writer query)) self input
  rw [actual]
  simp only [RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.body]
  rw [logged]
  simpa only [StateT.run_map, Functor.map_map, Prod.map_def, id_eq] using mapped

omit [FrameDispatchFallback.Operations] in
theorem body_preserved (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (self : beaconcrypt_public_wrapper.beacon.Beacon) (input : Slice U8)
    (before : Backend n KemSK × (P × SourceLog))
    (result : (RustM AdapterPublicFinishBody.Result × Backend n KemSK) × (P × SourceLog))
    (supported : result ∈ support
      (RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.body configuration created
        RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage self input before)) :
    fold result.2.2 = fold before.2.2 := by
  have law := congrArg (fun work => Prod.snd <$> work) (body configuration seed created self input before)
  simp only [Functor.map_map] at law
  exact RegistrationNativePlatformPublicAdapterArchivalStageFold.constant_support _ _ _ _ law result supported

omit [FrameDispatchFallback.Operations] in
theorem run_preserved (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (before : Store n KemSK R (P × SourceLog)) (index : Nat) (input : Slice U8)
    (result : RustM (Option Pqxdh.Bytes × Store n KemSK R (P × SourceLog)) ×
      (Backend n KemSK × (P × SourceLog)))
    (supported : result ∈ support
      (RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.run configuration created
        RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage before index input)) :
    fold result.2.2.2 = fold before.backend.2.2 := by
  unfold RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.run at supported
  cases selected : before.beacons index with
  | none =>
    simp only [selected, support_pure, Set.mem_singleton_iff] at supported
    cases supported
    rfl
  | some self =>
    simp only [selected, support_map, Set.mem_image] at supported
    obtain ⟨packet, reached, same⟩ := supported
    cases same
    obtain ⟨raw, reached, same⟩ := reached
    cases same
    change fold raw.2.2 = fold before.backend.2.2
    exact body_preserved configuration seed created self input before.backend raw reached

omit [FrameDispatchFallback.Operations] in
theorem operation_preserved (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P)
    (index : Nat) (input : Slice U8)
    (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P (Option Pqxdh.Bytes))
    (supported : result ∈ support
      (RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.operation configuration created before index input)) :
    fold result.2.2.2 = fold before.backend.2.2 := by
  unfold RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.operation at supported
  rw [support_map] at supported
  obtain ⟨packet, reached, same⟩ := supported
  cases same
  exact run_preserved configuration seed created before index input packet reached

omit [FrameDispatchFallback.Operations] in
theorem operation (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P)
    (index : Nat) (input : Slice U8) :
    (fun result => (RegistrationNativePlatformPublicAdapterSourceEvents.outcome result,
      fold result.2.2.2)) <$>
      RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.operation configuration created before index input =
    (fun result => (result, fold before.backend.2.2)) <$>
      (RegistrationNativePlatformPublicAdapterSourceEvents.outcome <$>
        RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.operation configuration created before index input) :=
  RegistrationNativePlatformPublicAdapterArchivalStageFold.joint_of_constant _ _ _ _
    (operation_preserved configuration seed created before index input)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationFinish


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationFinish.body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationFinish.body

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationFinish.body_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationFinish.body_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationFinish.run_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationFinish.run_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationFinish.operation_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationFinish.operation_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationFinish.operation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthenticationFinish.operation
