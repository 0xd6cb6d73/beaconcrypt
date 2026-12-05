-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFinishLoggedJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootSource
/-! The literal configured SDK Finish body has the same reached Stage sample as the actual current native factor, after filtering only source open/close receipts. The complete source log remains on the original side and all physical effects remain real. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePhysicalSource
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
private theorem map_apply {T X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : X → Y) (work : StateT T m X) (before : T) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)




local notation "Native" => RegistrationNativeExperiment.State n KemSK source
local notation "SourceLog" => RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource (stages)

omit [FrameDispatchFallback.Operations] in
/-- The actual selected SDK body retains its exact source Stage history jointly with the full native factor sample; no caller source/body correspondence is supplied. -/
theorem active (self : beaconcrypt_public_wrapper.beacon.Beacon) (pending : registration.BeaconPending)
    (prekey oneTimeKey : beaconcrypt_crypto.crypto_kx.KeyPair) (kem : beaconcrypt_crypto.crypto_kem.mlkem768.KeyPair)
    (stored : self.state = .InitSent pending prekey oneTimeKey kem) (input : Slice U8)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (before : Native) (index : Nat) (selected : before.beacons[index]? = some owner)
    (phase : owner.phase = .initSent pending oneTime) (previous : P)
    (objects : RegistrationNativePlatformPublicAdapterDispatcherCore.Private configuration created credential (before, previous))
    (sourceSelected : objects.base.objects.beacons index = some self) (past : SourceLog) :
    (fun result => stages result.2.2) <$>
      RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.body configuration created
        RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage self input
          (RegistrationNativePlatformPublicAdapterPhysicalBackend.erase (RegistrationNativePlatformSdkReification.backend before), (previous, past)) =
      Prod.snd <$> RegistrationNativePlatformPublicAdapterFinishLoggedFactor.sample setup wire id coins checks
        configuration.agreement.representation created pending (AdapterPublicFinishLifetime.packet input)
          owner oneTime before previous (stages past) := by
  have actual := RegistrationNativePlatformPublicAdapterFinishLoggedJoint.active_source configuration created credential
    self pending prekey oneTimeKey kem stored input owner oneTime before index selected phase previous objects sourceSelected
      RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage past
  have filtered := congrArg (Functor.map (fun result => stages result.2.2)) actual
  simp only [Functor.map_map] at filtered
  have original := filtered.symm
  change (fun result => stages result.2.2) <$>
      RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.body configuration created
        RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage self input
          (RegistrationNativePlatformPublicAdapterPhysicalBackend.erase (RegistrationNativePlatformSdkReification.backend before), (previous, past)) =
    (fun result => stages result.2) <$>
      RegistrationNativePlatformPublicAdapterFinishLoggedFactor.sample setup wire RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage coins checks
        configuration.agreement.representation created pending (AdapterPublicFinishLifetime.packet input)
          owner oneTime before previous past at original
  have sampled := congrArg (Functor.map Prod.snd)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource.sample coins setup wire checks
      configuration.agreement.representation created pending (AdapterPublicFinishLifetime.packet input)
        owner oneTime before previous past)
  simp only [Functor.map_map] at sampled
  exact original.trans sampled

/-- The actual full SDK Finish callback retains exactly its sampled source log through carrier storage, reply projection and source failure handling. -/
theorem run (index : Nat) (input : Slice U8)
    (before : RegistrationNativePlatformExtractedSdkPublic.State
      (RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential)) (past : SourceLog) :
    (fun result => stages result.2.2) <$>
      RegistrationNativePlatformPublicAdapterLoggedFinish.run configuration created credential index input before past =
    (fun result => stages result.2) <$>
      (RegistrationNativePlatformPublicAdapterLoggedFinish.augmentation configuration created credential index input before past).sample := by
  unfold RegistrationNativePlatformPublicAdapterLoggedFinish.run
  simp only [Functor.map_map]
  have erased := congrArg (Functor.map (fun result => stages result.2))
    (PFunctor.FreeM.map_attachSupp
      (RegistrationNativePlatformPublicAdapterLoggedFinish.augmentation configuration created credential index input before past).sample)
  simp only [Functor.map_map] at erased
  exact erased

/-- The complete actual SDK callback, including its returned source store and failure paths, has the same active first-record Stage sample. -/
theorem active_run (self : beaconcrypt_public_wrapper.beacon.Beacon) (pending : registration.BeaconPending)
    (prekey oneTimeKey : beaconcrypt_crypto.crypto_kx.KeyPair) (kem : beaconcrypt_crypto.crypto_kem.mlkem768.KeyPair)
    (stored : self.state = .InitSent pending prekey oneTimeKey kem) (input : Slice U8)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (before : Native) (index : Nat) (selected : before.beacons[index]? = some owner)
    (phase : owner.phase = .initSent pending oneTime) (previous : P)
    (objects : RegistrationNativePlatformPublicAdapterDispatcherCore.Private configuration created credential (before, previous))
    (sourceSelected : objects.base.objects.beacons index = some self)
    (audit : RegistrationNativePlatformPublicAdapterTypedAudit.Audit RegistrationNativeRawAdapter.TypedSpec (Native × P)) (past : SourceLog) :
    (fun result => stages result.2.2) <$>
      RegistrationNativePlatformPublicAdapterLoggedFinish.run configuration created credential index input ⟨((before, previous), audit), objects⟩ past =
      Prod.snd <$> RegistrationNativePlatformPublicAdapterFinishLoggedFactor.sample setup wire id coins checks
        configuration.agreement.representation created pending (AdapterPublicFinishLifetime.packet input)
          owner oneTime before previous (stages past) := by
  have actual := congrArg (Functor.map (fun result => stages result.2.2.2))
    (RegistrationNativePlatformPublicAdapterLoggedFinish.source_joint configuration created credential index input
      ⟨((before, previous), audit), objects⟩ past)
  simp only [Functor.map_map] at actual
  change (fun result => stages result.2.2) <$>
      RegistrationNativePlatformPublicAdapterLoggedFinish.run configuration created credential index input ⟨((before, previous), audit), objects⟩ past =
    (fun result => stages result.2.2.2) <$>
      RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.operation configuration created
        (RegistrationNativePlatformPublicAdapterLoggedCommon.physical
          (RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential)
          (RegistrationNativePlatformPublicAdapterAuditLowModel.physical configuration created credential)
          (⟨((before, previous), audit), objects⟩, past)) index input at actual
  rw [actual]
  unfold RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.operation
    RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.run
  have found : (RegistrationNativePlatformPublicAdapterLoggedCommon.physical
      (RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential)
      (RegistrationNativePlatformPublicAdapterAuditLowModel.physical configuration created credential)
      (⟨((before, previous), audit), objects⟩, past)).beacons index = some self := sourceSelected
  rw [found]
  simp only [Functor.map_map]
  have body := active configuration created credential self pending prekey oneTimeKey kem stored input owner oneTime before index selected phase previous objects sourceSelected past
  rw [← body]
  congr 1
  congr 1
  change (RegistrationNativePlatformPublicAdapterPhysicalBackend.erase
    (RegistrationNativePlatformPublicAdapterStore.erase objects.base.objects).backend.1,
      ((RegistrationNativePlatformPublicAdapterStore.erase objects.base.objects).backend.2, past)) = _
  rw [RegistrationNativePlatformPublicAdapterStore.retained configuration.view configuration.views setup.joint
    created credential (before, previous) objects.base]
  rfl

/-- The literal opened-and-closed source callback has the same first-record Stage sample; its chronological open/close receipts remain in the full source tape. -/
theorem active_callback (self : beaconcrypt_public_wrapper.beacon.Beacon) (pending : registration.BeaconPending)
    (prekey oneTimeKey : beaconcrypt_crypto.crypto_kx.KeyPair) (kem : beaconcrypt_crypto.crypto_kem.mlkem768.KeyPair)
    (stored : self.state = .InitSent pending prekey oneTimeKey kem) (input : Slice U8)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (before : Native) (index : Nat) (selected : before.beacons[index]? = some owner)
    (phase : owner.phase = .initSent pending oneTime) (previous : P)
    (objects : RegistrationNativePlatformPublicAdapterDispatcherCore.Private configuration created credential (before, previous))
    (sourceSelected : objects.base.objects.beacons index = some self)
    (audit : RegistrationNativePlatformPublicAdapterTypedAudit.Audit RegistrationNativeRawAdapter.TypedSpec (Native × P)) (past : SourceLog) :
    (fun result => stages result.2.2) <$>
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential (.inl (.inr (.finish index input)))).run
        (⟨((before, previous), audit), objects⟩, past) =
      Prod.snd <$> RegistrationNativePlatformPublicAdapterFinishLoggedFactor.sample setup wire id coins checks
        configuration.agreement.representation created pending (AdapterPublicFinishLifetime.packet input)
          owner oneTime before previous (stages past) := by
  have actual := active_run configuration created credential self pending prekey oneTimeKey kem stored input owner oneTime
    before index selected phase previous objects sourceSelected audit
      (past ++ [.opened (.inl (.inr (.finish index input)))
        (RegistrationNativePlatformPublicAdapterAuditLowModel.physical configuration created credential ((before, previous), audit) objects)])
  simp only [RegistrationNativePlatformPublicAdapterLoggedJoint.handler,
    RegistrationNativePlatformPublicAdapterLoggedCommon.handler, StateT.run, Functor.map_map,
    RegistrationNativePlatformPublicAdapterLoggedCommon.closed]
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource.stages,
    List.filterMap_append, List.filterMap_cons, RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource.select,
    List.filterMap_nil, List.append_nil] at actual ⊢
  exact actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePhysicalSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePhysicalSource.active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePhysicalSource.active

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePhysicalSource.run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePhysicalSource.run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePhysicalSource.active_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePhysicalSource.active_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePhysicalSource.active_callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePhysicalSource.active_callback
