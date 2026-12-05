-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishProgramCut
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFinishLoggedPhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCarrier
/-! Successful configured source Finish derives the root and complete installed kernel from its own physical authentication/agreement/record execution. All external state and the genuine source stage are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformSdkReification (Backend)
open RegistrationNativePlatformPublicAdapterSourceTrace (Stage)
open RegistrationNativePlatformPackedState (pack pure_pack bind_pack)
variable {n : Nat} {I KemSK P E R Error Log : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins
local notation "writer" => RegistrationNativePlatformConcreteSource.writer configuration.reservePackets
local notation "PhysicalM" => StateT (Backend n KemSK) (StateT P ProbComp)

omit [FrameDispatchFallback.Operations] in
/-- The literal configured physical Finish body determines its own source root, exact installed object and first-record stage; both physical poststates are retained. -/
theorem body_success (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (note : Stage → Log)
    (self : beaconcrypt_public_wrapper.beacon.Beacon) (input : Slice U8)
    (application : alloc.vec.Vec U8) (current : beaconcrypt_public_wrapper.beacon.Beacon)
    (before after : Backend n KemSK) (previous next : P) (past events : List Log)
    (supported : ((.ok (.Some application, current), after), (next, events)) ∈ support
      (RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.body configuration created note self input (before, previous, past))) :
    ∃ (initial : registration.BeaconInitialKdf) (completed : registration.CompletedBeacon),
      RawCtxSourceChainHandles.nativeKernel setup.source id <$>
        RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.beacon initial.agreement.root = .ok completed.kernel ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.Positioned setup.source (.beacon initial completed) ∧
      events = past ++ [note (.beaconFirstRecord initial (.ok (.Ok completed)))] ∧
      current = {self with
        identity_key_kid := completed.binding.assigned_key_id
        state := .Established completed.control completed.binding ⟨⟨some completed.kernel⟩⟩} ∧
      application.val = completed.application.val := by
  let : CryptoOperations (RustT PhysicalM) := RegistrationNativePlatformPublicAdapterUniformObserver.operations
    (RegistrationNativePlatformSdkFinishSampling.uniformP coins) originalCrypto
  let trusted : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) PhysicalM := RegistrationNativePlatformSdkFinishPhysicalBody.trusted coins setup checks configuration.agreement.representation created
  let model : AdapterPublicAgreementCommonModel.Model (m := PhysicalM) setup configuration.view := RegistrationNativePlatformSdkFinishPhysicalBody.model (n := n) coins setup configuration.view
    (RegistrationNativePlatformPublicAdapterConfiguration.common configuration)
  simp only [RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.body, support_map] at supported
  obtain ⟨⟨⟨⟨reply, logAfter⟩, backendAfter⟩, platformAfter⟩, called, same⟩ := supported
  have replyEq : reply = .ok (.Some application, current) := congrArg (fun result => result.1.1) same
  have backendEq : backendAfter = after := congrArg (fun result => result.1.2) same
  have platformEq : platformAfter = next := congrArg (fun result => result.2.1) same
  have logEq : logAfter = events := congrArg (fun result => result.2.2) same
  rw [replyEq, backendEq, platformEq, logEq] at called
  have literal := RegistrationNativePlatformPublicAdapterFinishSourceObservedProgram.source (m := PhysicalM)
    setup RegistrationNativeConcreteCodec.wire trusted note configuration.view model configuration.erased
    (fun bytes => StateT.lift (configuration.parseEd bytes)) (fun bytes key => StateT.lift (configuration.verifyEd bytes key))
    (fun query => StateT.lift (writer query)) self input
  rw [literal] at called
  have packed : ((.ok (.Some application, current), events), (after, next)) ∈ support
      ((pack ((RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.program setup RegistrationNativeConcreteCodec.wire
        trusted note configuration.view model self input).run past)).run (before, previous)) :=
    (RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mpr called
  have hom : Cslib.IsMonadHom PhysicalM (StateT (Backend n KemSK × P) ProbComp)
      (fun {A} (work : PhysicalM A) => pack work) := Cslib.IsMonadHom.mk' pure_pack bind_pack
  obtain ⟨pending, prekey, oneTime, kem, control, authenticated, agreed, initial, completed, authAfter, recordBefore,
      _phase, _aborted, _authCalled, _agreementCalled, began, recordCalled, stageEq, stored, bytesEq⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureFinishProgramCut.program_success setup RegistrationNativeConcreteCodec.wire
      hom trusted note configuration.view model self input application current past events (before, previous) (after, next) packed
  have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureFinishBirth.source_initial_nested
    setup RegistrationNativeConcreteCodec.wire trusted configuration.erased agreed initial began completed
    recordBefore.1 after recordBefore.2 next
    ((RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mp recordCalled)
  have agreementEq := (RegistrationNativePlatformPublicAdapterLiveDisclosureBeaconBirth.pending agreed initial began).1
  rw [← agreementEq] at actual
  have positioned := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.beacon_positioned
    setup.source initial.agreement.root completed.kernel actual
  exact ⟨initial, completed, actual, positioned, stageEq, stored, bytesEq⟩

omit [FrameDispatchFallback.Operations] in
/-- The literal configured body preserves its selected source kernel on a normal None result, even when invoked on an existing established session. -/
theorem body_none_kernel (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (note : Stage → Log)
    (self : beaconcrypt_public_wrapper.beacon.Beacon) (input : Slice U8)
    (current : beaconcrypt_public_wrapper.beacon.Beacon)
    (before after : Backend n KemSK) (previous next : P) (past events : List Log)
    (supported : ((.ok (.None, current), after), (next, events)) ∈ support
      (RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.body configuration created note self input (before, previous, past))) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.beaconKernel current.state =
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.beaconKernel self.state := by
  let : CryptoOperations (RustT PhysicalM) := RegistrationNativePlatformPublicAdapterUniformObserver.operations
    (RegistrationNativePlatformSdkFinishSampling.uniformP coins) originalCrypto
  let trusted : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) PhysicalM :=
    RegistrationNativePlatformSdkFinishPhysicalBody.trusted coins setup checks configuration.agreement.representation created
  let model : AdapterPublicAgreementCommonModel.Model (m := PhysicalM) setup configuration.view :=
    RegistrationNativePlatformSdkFinishPhysicalBody.model (n := n) coins setup configuration.view
      (RegistrationNativePlatformPublicAdapterConfiguration.common configuration)
  simp only [RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.body, support_map] at supported
  obtain ⟨⟨⟨⟨reply, logAfter⟩, backendAfter⟩, platformAfter⟩, called, same⟩ := supported
  have replyEq : reply = .ok (.None, current) := congrArg (fun result => result.1.1) same
  have backendEq : backendAfter = after := congrArg (fun result => result.1.2) same
  have platformEq : platformAfter = next := congrArg (fun result => result.2.1) same
  have logEq : logAfter = events := congrArg (fun result => result.2.2) same
  rw [replyEq, backendEq, platformEq, logEq] at called
  have literal := RegistrationNativePlatformPublicAdapterFinishSourceObservedProgram.source (m := PhysicalM)
    setup RegistrationNativeConcreteCodec.wire trusted note configuration.view model configuration.erased
    (fun bytes => StateT.lift (configuration.parseEd bytes)) (fun bytes key => StateT.lift (configuration.verifyEd bytes key))
    (fun query => StateT.lift (writer query)) self input
  rw [literal] at called
  have packed : ((.ok (.None, current), events), (after, next)) ∈ support
      ((pack ((RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.program setup RegistrationNativeConcreteCodec.wire
        trusted note configuration.view model self input).run past)).run (before, previous)) :=
    (RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mpr called
  have hom : Cslib.IsMonadHom PhysicalM (StateT (Backend n KemSK × P) ProbComp)
      (fun {A} (work : PhysicalM A) => pack work) := Cslib.IsMonadHom.mk' pure_pack bind_pack
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureFinishProgramCut.program_none_kernel
    setup RegistrationNativeConcreteCodec.wire hom trusted note configuration.view model
      self input current past events (before, previous) (after, next) packed

omit [FrameDispatchFallback.Operations] in
/-- A successful source Finish selects its own actual Beacon and installs only that owner, at the root carried by the same first-record source stage. -/
theorem operation_success (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P) (index : Nat) (input : Slice U8)
    (application : Pqxdh.Bytes) (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (backend : Backend n KemSK × (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))
    (supported : (.ok (some application, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.operation configuration created before index input)) :
    ∃ (self : beaconcrypt_public_wrapper.beacon.Beacon) (initial : registration.BeaconInitialKdf) (completed : registration.CompletedBeacon),
      before.beacons index = some self ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.Positioned setup.source (.beacon initial completed) ∧
      backend.2.2 = before.backend.2.2 ++
        [RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage (.beaconFirstRecord initial (.ok (.Ok completed)))] ∧
      objects = {RegistrationNativePlatformPublicAdapterSourceRuntime.objects before with
        beacons := Function.update before.beacons index
          (some {self with
            identity_key_kid := completed.binding.assigned_key_id
            state := .Established completed.control completed.binding ⟨⟨some completed.kernel⟩⟩})} := by
  unfold RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.operation
    RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.run at supported
  cases selected : before.beacons index with
  | none =>
    simp only [selected, map_pure, mem_support_pure_iff] at supported
    have impossible : (some application : Option Pqxdh.Bytes) = none :=
      congrArg Prod.fst (RustM.ok.inj (congrArg Prod.fst supported))
    cases impossible
  | some self =>
    simp only [selected, Functor.map_map, support_map] at supported
    obtain ⟨⟨⟨reply, backendAfter⟩, platformAfter, events⟩, called, same⟩ := supported
    cases reply with
    | fail error =>
      have impossible := congrArg Prod.fst same
      change RustM.fail error = RustM.ok (some application, objects) at impossible
      cases impossible
    | div =>
      have impossible := congrArg Prod.fst same
      change RustM.div = RustM.ok (some application, objects) at impossible
      cases impossible
    | ok word =>
      rcases word with ⟨optional, current⟩
      cases optional with
      | none =>
        have impossible := congrArg Prod.fst (RustM.ok.inj (congrArg Prod.fst same))
        change none = some application at impossible
        cases impossible
      | some plaintext =>
        have returned := RustM.ok.inj (congrArg Prod.fst same)
        have objectEq : RegistrationNativePlatformPublicAdapterSourceRuntime.objects
            (RegistrationNativePlatformPublicAdapterStore.beacon before index current
              (RegistrationNativePlatformPublicAdapterPhysicalBackend.persistent (backendAfter, platformAfter, events))) = objects :=
          congrArg Prod.snd returned
        have eventsEq : events = backend.2.2 := congrArg (fun result => result.2.2.2) same
        obtain ⟨initial, completed, _actual, positioned, stageEq, stored, _bytes⟩ :=
          body_success configuration created RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage self input plaintext current
            before.backend.1 backendAfter before.backend.2.1 platformAfter before.backend.2.2 events called
        refine ⟨self, initial, completed, rfl, positioned, eventsEq.symm.trans stageEq, ?_⟩
        rw [stored] at objectEq
        exact objectEq.symm

omit [FrameDispatchFallback.Operations] in
/-- An actual normal rejected or inactive source Finish preserves every source record kernel. -/
theorem operation_none_kernel (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P) (index : Nat) (input : Slice U8)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (backend : Backend n KemSK × (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))
    (supported : (.ok (none, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.operation configuration created before index input)) :
    ∀ owner, RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel configuration.views owner objects =
      RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel configuration.views owner
        (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) := by
  unfold RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.operation
    RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.run at supported
  cases selected : before.beacons index with
  | none =>
    simp only [selected, map_pure, mem_support_pure_iff] at supported
    have objectEq : objects = RegistrationNativePlatformPublicAdapterSourceRuntime.objects before :=
      congrArg Prod.snd (RustM.ok.inj (congrArg Prod.fst supported))
    rw [objectEq]
    exact fun _ => rfl
  | some self =>
    simp only [selected, Functor.map_map, support_map] at supported
    obtain ⟨⟨⟨reply, backendAfter⟩, platformAfter, events⟩, called, same⟩ := supported
    cases reply with
    | fail error =>
      have impossible := congrArg Prod.fst same
      change RustM.fail error = RustM.ok (none, objects) at impossible
      cases impossible
    | div =>
      have impossible := congrArg Prod.fst same
      change RustM.div = RustM.ok (none, objects) at impossible
      cases impossible
    | ok word =>
      rcases word with ⟨optional, current⟩
      cases optional with
      | some plaintext =>
        have impossible := congrArg Prod.fst (RustM.ok.inj (congrArg Prod.fst same))
        change some (TranscriptAuthParts.absSlice plaintext) = none at impossible
        cases impossible
      | none =>
        have returned := RustM.ok.inj (congrArg Prod.fst same)
        have objectEq : RegistrationNativePlatformPublicAdapterSourceRuntime.objects
            (RegistrationNativePlatformPublicAdapterStore.beacon before index current
              (RegistrationNativePlatformPublicAdapterPhysicalBackend.persistent (backendAfter, platformAfter, events))) = objects :=
          congrArg Prod.snd returned
        have sameKernel := body_none_kernel configuration created RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage self input current
          before.backend.1 backendAfter before.backend.2.1 platformAfter before.backend.2.2 events called
        intro owner
        rw [← objectEq]
        cases owner with
        | serverPeer identifier => rfl
        | beacon other =>
          by_cases equal : other = index
          · subst other
            simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel,
              RegistrationNativePlatformPublicAdapterStore.beacon, RegistrationNativePlatformPublicAdapterSourceRuntime.objects,
              Function.update_self, selected, Option.bind_some] using sameKernel
          · simp only [RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel,
              RegistrationNativePlatformPublicAdapterStore.beacon, RegistrationNativePlatformPublicAdapterSourceRuntime.objects,
              Function.update_of_ne equal]

omit [FrameDispatchFallback.Operations] in
/-- Successful actual source Finish preserves every existing stream and assigns only its addressed Beacon the root of its own reached first-record stage. -/
theorem operation_positioned (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P) (index : Nat) (input : Slice U8)
    (application : Pqxdh.Bytes) (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (backend : Backend n KemSK × (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))
    (supported : (.ok (some application, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.operation configuration created before index input))
    (origins : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner → RatchetChain × RatchetChain)
    (prior : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCarrier.PositionedObjects
      setup.source.crypto configuration.views origins (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)) :
    ∃ (initial : registration.BeaconInitialKdf) (completed : registration.CompletedBeacon),
      backend.2.2 = before.backend.2.2 ++
        [RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage (.beaconFirstRecord initial (.ok (.Ok completed)))] ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCarrier.PositionedObjects setup.source.crypto configuration.views
        (Function.update origins (.beacon index)
          (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins setup.source (.beacon initial completed))) objects := by
  obtain ⟨self, initial, completed, _selected, born, stageEq, objectEq⟩ :=
    operation_success configuration created before index input application objects backend supported
  refine ⟨initial, completed, stageEq, ?_⟩
  intro owner kernel found
  by_cases same : owner = .beacon index
  · subst owner
    rw [objectEq] at found
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel, Function.update_self, Option.bind_some,
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.beaconKernel] at found
    have kernelEq : completed.kernel = kernel := Option.some.inj found
    rw [← kernelEq, Function.update_self]
    exact born
  · rw [Function.update_of_ne same]
    apply prior owner kernel
    rw [objectEq] at found
    cases owner with
    | serverPeer identifier => exact found
    | beacon other =>
      have different : other ≠ index := by
        intro equal
        exact same (congrArg RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner.beacon equal)
      simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel, RegistrationNativePlatformPublicAdapterSourceRuntime.objects,
        Function.update_of_ne different] using found

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep.body_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep.body_success
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep.body_none_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep.body_none_kernel
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep.operation_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep.operation_success
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep.operation_none_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep.operation_none_kernel
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep.operation_positioned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep.operation_positioned
