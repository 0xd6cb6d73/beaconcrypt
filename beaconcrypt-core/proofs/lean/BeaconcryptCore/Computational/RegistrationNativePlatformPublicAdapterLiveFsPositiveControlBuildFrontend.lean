-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBuildGate
/-! Actual one-use Build admission uses the same reached frontend and complete World store. Presence, hashing and reservation retain their real state changes; source rendering preserves peer presence without a kernel or byte injectivity assumption. Local token and constructor fields must be derived by the initialized-prefix wrapper. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Rendering the complete actual Server store preserves whether an assigned peer exists, regardless of kernel aliases. -/
theorem peer_presence_render (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (before : StateH n source P KemSK) (key : U64) :
    (((projW crypto root before).1.1.1.server.world.world.1.server).bind
      fun server => server.records.server.peers key).isSome =
      ((serverStoreH before).bind fun server => server.records.server.peers key).isSome := by
  change (((serverStoreH before).map
    (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.nativeServer (renderKernel crypto root))).bind
      fun server => server.records.server.peers key).isSome = _
  cases stored : serverStoreH before with
  | none => rfl
  | some server =>
      cases peer : server.records.server.peers key <;>
        simp [RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.nativeServer,
          RawCtxGenericRoleStorage.nativeServer, peer]

/-- Source vacancy of the same rendered store implies the literal actual occupancy reply is false, without kernel injectivity. -/
theorem source_peer_absent (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (before : StateH n source P KemSK) (key : U64)
    (selected : PqxdhRecordLiftWorld.Server)
    (found : (projW crypto root before).1.1.1.server.world.world.1.server = some selected)
    (vacant : selected.records.server.peers key = none) :
    ((serverStoreH before).bind fun server => server.records.server.peers key).isSome = false := by
  simpa only [found, Option.bind_some, vacant, Option.isSome_none] using
    (peer_presence_render crypto root before key).symm

/-- Actual occupancy performs its original administrative charge and retains every other complete H coordinate. -/
def buildPresenceAfter (before : StateH n source P KemSK) : StateH n source P KemSK :=
  let native := before.1.1
  let world := chargeKindH .administrative native.server.world.world
  (({ native with server := { native.server with world := { native.server.world with world := world } } },
    before.1.2), before.2)

/-- The literal actual occupancy callback keeps its reached charge under any cell interpretation. -/
theorem peer_present_run (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (before : StateH n source P KemSK) (key : U64) :
    simulateQ cells ((worldWorkH (effectsH (.inr (.peerPresent key)))).run before) =
      pure (((serverStoreH before).bind fun server => server.records.server.peers key).isSome,
        buildPresenceAfter before) := by
  simp only [worldWorkH, nativeWorkH, effectsH, capabilityH, StateT.run, map_pure, simulateQ_pure]
  rfl

/-- The actual AD hash always supplies its real digest while retaining reference, full-store and frontend fields through its genuine shared-cache effects. -/
theorem ad_hash_supported (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (request : registration.HashRequest) (before : StateH n source P KemSK)
    (result : RegistrationServerAdHash.DigestReply × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells ((adHashH request).run before))) :
    ∃ digest, result.1 = .Some digest ∧ ReferenceFrame before result.2 ∧
      serverStoreH result.2 = serverStoreH before ∧ frontendImage result.2 = frontendImage before := by
  have actual := PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported
  have frame := RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.ad_hash_frame request before result actual
  simp only [adHashH, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at actual
  obtain ⟨hashed, member, rfl⟩ := actual
  exact ⟨RegistrationAuthenticationShared.digestArray hashed.1, rfl, frame,
    world_server_store _ before hashed
      (fun point entered => effects_server_store (.inr (.hash (RegistrationInputs.hashBytes request)))
        True.intro before.1.1.server.world.world point entered) member,
    world_image _ before hashed member⟩

/-- Actual pin selection returns the complete supplied stored pin and the same full H state. -/
theorem pin_selection_run (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (before : StateH n source P KemSK) (pin : session.ServerAuthenticationPin) :
    simulateQ cells ((pinSelectionH pin).run before) = pure (.ok (.Some pin), before) := by
  simp only [pinSelectionH, StateT.run_pure, simulateQ_pure]

/-- A literal configured pure platform reservation retains every complete H coordinate through the actual platform lens. -/
theorem platform_pure_run {Value : Type} (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (before : StateH n source P KemSK) (value : Value) :
    simulateQ cells ((platformWorkH (pure value : StateT P ProbComp Value)).run before) =
      pure (value, before) := by
  simp only [platformWorkH, StateT.run_pure, simulateQ_pure, map_pure]
  rfl

/-- Every actual presence poststate retains all reference, complete Server-store and frontend fields, while its administrative charge remains real. -/
theorem presence_after_fields (before : StateH n source P KemSK) :
    ReferenceFrame before (buildPresenceAfter before) ∧
      serverStoreH (buildPresenceAfter before) = serverStoreH before ∧
      frontendImage (buildPresenceAfter before) = frontendImage before :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The original AD descriptor requests its exact transcript before resuming with the actual digest at the reached hash state. -/
theorem ad_derive_run (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (pending : RegistrationBoundKeySchedule.PublicAd) (before : StateH n source P KemSK) :
    simulateQ cells
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive adHashH pending).run before) =
      (fun actual => (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume pending actual.1,
        actual.2)) <$> simulateQ cells ((adHashH (.Single pending.input.to_slice)).run before) := by
  have requested : (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).request =
      .ok (.Single pending.input.to_slice) := rfl
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive, requested,
    bind_pure_comp, StateT.run_map, simulateQ_map]

/-- Actual AD derivation consumes its real supported hash result and preserves its reached state while internally producing the public initializer. -/
theorem ad_derive_supported (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (pending : RegistrationBoundKeySchedule.PublicAd) (before : StateH n source P KemSK)
    (result : RustM (core.result.Result RegistrationBoundKeySchedule.PublicInitial pqxdh.ServerState) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive adHashH pending).run before))) :
    ∃ initial, result.1 = .ok (.Ok initial) ∧ initial.candidate = pending.candidate ∧
      initial.application = pending.application ∧ initial.binding.server_pin = pending.binding.server_pin ∧
      ReferenceFrame before result.2 ∧ serverStoreH result.2 = serverStoreH before ∧
      frontendImage result.2 = frontendImage before := by
  rw [ad_derive_run] at supported
  obtain ⟨actual, called, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
  obtain ⟨digest, returned, frame, store, image⟩ :=
    ad_hash_supported cells (.Single pending.input.to_slice) before actual called
  obtain ⟨initial, resumed, candidate, application, pin⟩ := initial_resume_admitted pending digest
  exact ⟨initial,
    (congrArg (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume pending) returned).trans resumed,
    candidate, application, pin, frame, store, image⟩

section Runtime
variable {E I : Type} {base : OracleSpec I} [AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)

/-- The original complete frontend runs its exact stored-pin selection before every later stage at the same full base state. -/
theorem frontend_pin_run
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : StateH n source P KemSK) :
    let service := buildServiceH cfg.setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
      cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer
    ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete adHashH pinSelectionH
      (platformWorkH cfg.reservePeer) (fun key => worldWorkH (effectsH (.inr (.peerPresent key))))
      service ready application).run front).run before =
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
        (fun request => StateT.lift (adHashH request)) (StateT.lift (platformWorkH cfg.reservePeer))
        (fun key => StateT.lift (worldWorkH (effectsH (.inr (.peerPresent key)))))
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service)
        front.control ready application (.ok (.Some front.pin))).run front).run before := by
  simpa only [pinSelectionH, pure_bind] using
    congrArg (fun work : HM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM (Option (U64 × alloc.vec.Vec U8)) × RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) => work.run before)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete_run adHashH pinSelectionH
        (platformWorkH cfg.reservePeer) (fun key => worldWorkH (effectsH (.inr (.peerPresent key))))
        (buildServiceH cfg.setup
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
          cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer)
        ready application front)

/-- Original token zero is cleared before the actual application, pin and completion stages; unrelated frontend and base state remain current. -/
theorem frontend_take_zero_run
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (roster : front.sessions = [some ready]) (before : StateH n source P KemSK) :
    let service := buildServiceH cfg.setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
      cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer
    ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build adHashH pinSelectionH
      (platformWorkH cfg.reservePeer) (fun key => worldWorkH (effectsH (.inr (.peerPresent key))))
      service 0 (some application)).run front).run before =
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete adHashH pinSelectionH
        (platformWorkH cfg.reservePeer) (fun key => worldWorkH (effectsH (.inr (.peerPresent key))))
        service ready application).run { front with sessions := [none] }).run before := by
  simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take, roster]

end Runtime

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.peer_presence_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.peer_presence_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.source_peer_absent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.source_peer_absent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.buildPresenceAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.buildPresenceAfter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.peer_present_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.peer_present_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ad_hash_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ad_hash_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.pin_selection_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.pin_selection_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.platform_pure_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.platform_pure_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.presence_after_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.presence_after_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ad_derive_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ad_derive_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ad_derive_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ad_derive_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_pin_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_pin_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_take_zero_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_take_zero_run
