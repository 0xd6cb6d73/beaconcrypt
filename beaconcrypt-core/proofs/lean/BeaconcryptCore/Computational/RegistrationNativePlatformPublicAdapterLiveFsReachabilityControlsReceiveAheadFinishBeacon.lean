-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishExecutor
/-! The Beacon side of the registered session after the actual typed Finish of the honest fixture. On every supported outcome the Finish callback completes (`FinishOpen.finish_callback`), so its Beacon body ran response authentication, agreement and the source record executor to a successful completion for some agreement capability. The installed World owner of Beacon `0` is the established shell of that completion, with its kernel: the source-derived Beacon seed kernel, which is structurally valid with an empty skipped-key cache. The shell's pinned Server binding is the capability's Server binding and the shell's associated data is the capability's associated data. This holds for every shared KEM tag, HMAC and fresh bounds of the control and adds no premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishBeacon
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken (createdOutcomes)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt (BuildReceipt build_receipt)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (credential)
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativeExperiment.start RegistrationNativePlatformOrdinaryExperiment.run
  RegistrationNativePlatformSourceAccept.accept
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
local notation "taggedRepresentation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "Response" => PqxdhServerRegistrationPublication.Response
local notation "Env" => RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State
local notation "Owners" => RegistrationNativeBeaconFrontend.State control
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
variable {n : Nat}
local notation "Native" => RegistrationNativeExperiment.State n Unit control

/-- The Finish body with its three Beacon phases written out (as in `FinishOpen`). -/
private noncomputable def direct (sharedTag : RootOutput) (hmac : HmacSha512)
    (pending : registration.BeaconPending) (packet : registration.ResponsePacket)
    (owner : RegistrationNativeBeaconFrontend.Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    RegistrationNativeBeaconFrontend.M n Unit control RegistrationServerRoleBackend.State
      (RustM RegistrationNativeFinishFactor.Ending) := do
  let authenticated ← simulateQ (RegistrationNativeBeaconFrontend.authentication (taggedSetup sharedTag hmac) control)
    (RegistrationResponseExecutor.begin pending (.Some packet))
  match authenticated with
  | .ok (.Ok accepted) => RegistrationNativeFinishFactor.Ending.ofResult <$> (do
    let agreed ← simulateQ (RegistrationNativeBeaconFrontend.agreement (taggedSetup sharedTag hmac) owner oneTime)
      (RegistrationAgreementExecutor.beacon accepted)
    match agreed with
    | .ok (.BeaconComplete capability) =>
      RegistrationNativeFinishFactor.collapse <$> simulateQ (RegistrationNativeBeaconFrontend.record (taggedSetup sharedTag hmac) wire)
        (RegistrationBeaconRecordExecutor.begin capability)
    | .fail error => pure (.fail error)
    | .div => pure .div
    | .ok _ => pure (.ok none))
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok (.Err (.Rejected _)) => pure (.ok .rejected)
  | .ok (.Err (.Aborted _)) => pure (.ok (.finished none))

private theorem lift_map {A B : Type} (change : A → B)
    (work : RegistrationNativeBeaconPhaseCommutation.Lower n Unit RegistrationServerRoleBackend.State A) :
    RegistrationNativeBeaconPhaseCommutation.lift (source := control) (change <$> work) =
      change <$> RegistrationNativeBeaconPhaseCommutation.lift (source := control) work := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, RegistrationNativeBeaconPhaseCommutation.lift_bind]
  congr 1

private theorem body_direct (sharedTag : RootOutput) (hmac : HmacSha512)
    (pending : registration.BeaconPending) (packet : registration.ResponsePacket)
    (owner : RegistrationNativeBeaconFrontend.Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    RegistrationNativeBeaconPhaseCommutation.lift
      (RegistrationNativeFinishFactor.body (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
        (taggedSetup sharedTag hmac) wire pending (.Some packet) owner oneTime) =
      direct sharedTag hmac pending packet owner oneTime := by
  have authentication := funext (RegistrationNativeBeaconPhaseCommutation.authentication_lift
    (n := n) (Auxiliary := RegistrationServerRoleBackend.State) (source := control) (taggedSetup sharedTag hmac))
  have agreement := funext (RegistrationNativeBeaconPhaseCommutation.agreement_lift
    (n := n) (Auxiliary := RegistrationServerRoleBackend.State) (taggedSetup sharedTag hmac) owner oneTime)
  have record := funext (RegistrationNativeBeaconPhaseCommutation.record_lift
    (n := n) (Auxiliary := RegistrationServerRoleBackend.State) (source := control) (taggedSetup sharedTag hmac) wire)
  simp only [RegistrationNativeFinishFactor.body, RegistrationNativeBeaconPhaseCommutation.lift_bind,
    ← RegistrationNativeBeaconPhaseCommutation.simulate_lift, ← authentication, direct]
  congr 1
  funext authenticated
  cases authenticated with
  | fail error | div => simp only [RegistrationNativeFinishFactor.afterAuthentication, RegistrationNativeBeaconPhaseCommutation.lift_pure]
  | ok result => cases result with
    | Err failure =>
      cases failure <;> simp only [RegistrationNativeFinishFactor.afterAuthentication, RegistrationNativeBeaconPhaseCommutation.lift_pure]
    | Ok accepted =>
      simp only [RegistrationNativeFinishFactor.afterAuthentication]
      rw [lift_map]
      congr 1
      simp only [RegistrationNativeFinishFactor.accepted,
        RegistrationNativeBeaconPhaseCommutation.lift_bind, ← RegistrationNativeBeaconPhaseCommutation.simulate_lift, ← agreement]
      congr 1
      funext agreed
      cases agreed with
      | fail error | div => simp only [RegistrationNativeFinishFactor.afterAgreement, RegistrationNativeBeaconPhaseCommutation.lift_pure]
      | ok phase =>
        cases phase <;> simp only [RegistrationNativeFinishFactor.afterAgreement, RegistrationNativeBeaconPhaseCommutation.lift_pure]
        simp only [map_eq_bind_pure_comp, RegistrationNativeBeaconPhaseCommutation.lift_bind,
          ← RegistrationNativeBeaconPhaseCommutation.simulate_lift, ← record, Function.comp_apply, RegistrationNativeBeaconPhaseCommutation.lift_pure]
        rfl

private theorem lower_map {A B : Type} (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (f : A → B) (work : RegistrationNativeBeaconFrontend.M n Unit control RegistrationServerRoleBackend.State A) :
    RegistrationNativeMldsaShared.lower (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created (f <$> work) =
      f <$> RegistrationNativeMldsaShared.lower (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created work := by
  simp only [map_eq_bind_pure_comp, RegistrationNativeResponseAuthentication.lower_bind,
    Function.comp_apply, RegistrationNativeResponseAuthentication.lower_pure]
  rfl

/-- A successful lowered Finish body reaches a successful source record execution for some agreement capability. -/
private theorem direct_record (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (pending : registration.BeaconPending) (packet : registration.ResponsePacket)
    (owner : RegistrationNativeBeaconFrontend.Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (before after : RegistrationNativeMldsaShared.Local n Unit control) (completed : registration.CompletedBeacon)
    (supported : (.ok (.finished (some completed)), after) ∈ support ((RegistrationNativeMldsaShared.lower (taggedSetup sharedTag hmac) checks
      (taggedRepresentation sharedTag hmac) created (direct sharedTag hmac pending packet owner oneTime)).run before)) :
    ∃ (capability : agreement.BeaconAgreement) (recordBefore recordAfter : RegistrationNativeMldsaShared.Local n Unit control)
      (reply : RustM RegistrationBeaconRecordExecutor.Result),
      (reply, recordAfter) ∈ support ((RegistrationNativeMldsaShared.lower (taggedSetup sharedTag hmac) checks
        (taggedRepresentation sharedTag hmac) created
        (simulateQ (RegistrationNativeBeaconFrontend.record (taggedSetup sharedTag hmac) wire)
          (RegistrationBeaconRecordExecutor.begin capability))).run recordBefore) ∧
      RegistrationNativeFinishFactor.collapse reply = .ok (some completed) := by
  unfold direct at supported
  rw [RegistrationNativeResponseAuthentication.lower_bind] at supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨authReply, authAt⟩, _authCalled, following⟩ := supported
  cases authReply with
  | fail error =>
    simp only [RegistrationNativeResponseAuthentication.lower_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq,
      reduceCtorEq, false_and] at following
  | div =>
    simp only [RegistrationNativeResponseAuthentication.lower_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq,
      reduceCtorEq, false_and] at following
  | ok result =>
    cases result with
    | Err failure =>
      cases failure with
      | Rejected _ =>
        simp only [RegistrationNativeResponseAuthentication.lower_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq,
          RustM.ok.injEq, reduceCtorEq, false_and] at following
      | Aborted _ =>
        simp only [RegistrationNativeResponseAuthentication.lower_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq,
          RustM.ok.injEq, RegistrationNativeFinishFactor.Ending.finished.injEq, reduceCtorEq, false_and] at following
    | Ok accepted =>
      dsimp only at following
      rw [lower_map, StateT.run_map, support_map] at following
      obtain ⟨⟨inner, innerAt⟩, innerCalled, innerSame⟩ := following
      have innerReply : RegistrationNativeFinishFactor.Ending.ofResult inner = .ok (.finished (some completed)) :=
        congrArg Prod.fst innerSame
      have innerState : innerAt = after := congrArg Prod.snd innerSame
      have innerEq : inner = .ok (some completed) := by
        revert innerReply
        cases inner with
        | fail error | div => intro impossible; cases impossible
        | ok value => intro same; cases same; rfl
      rw [innerEq, innerState] at innerCalled
      have following := innerCalled
      rw [RegistrationNativeResponseAuthentication.lower_bind] at following
      simp only [StateT.run_bind, mem_support_bind_iff] at following
      obtain ⟨⟨agreeReply, agreeAt⟩, _agreeCalled, remaining⟩ := following
      cases agreeReply with
      | fail error =>
        simp only [RegistrationNativeResponseAuthentication.lower_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq,
          reduceCtorEq, false_and] at remaining
      | div =>
        simp only [RegistrationNativeResponseAuthentication.lower_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq,
          reduceCtorEq, false_and] at remaining
      | ok phase =>
        cases phase
        all_goals try (simp only [RegistrationNativeResponseAuthentication.lower_pure, StateT.run_pure, mem_support_pure_iff,
          Prod.mk.injEq, RustM.ok.injEq, reduceCtorEq, false_and] at remaining; done)
        case BeaconComplete capability =>
          dsimp only at remaining
          rw [lower_map, StateT.run_map, support_map] at remaining
          obtain ⟨⟨reply, recordAfter⟩, called, same⟩ := remaining
          exact ⟨capability, agreeAt, recordAfter, reply, called, congrArg Prod.fst same⟩

/-- On every supported actual Finish of the fixture, Beacon `0` is installed with a structurally valid kernel with an empty skipped-key cache, and its shell carries the Server binding and associated data of the agreement capability whose source record execution succeeded. -/
theorem finish_beacon (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (created : Created) (reached : ((Option Response × Ledger) × Native) × Unit)
    (prefixSupported : some (created, reached) ∈ support (createdOutcomes (n := n) sharedTag hmac bounds))
    (response : Response) (responseReply : reached.1.1.1 = some response)
    (after : (RustM (Option Pqxdh.Bytes) × Native) × Unit)
    (supported : after ∈ support (((implementation sharedTag hmac created credential
      (.inr (.finish 0 (RegistrationNativeWire.readResponse wire response.serialized)))).run reached.1.2).run reached.2)) :
    ∃ (owner : RegistrationNativeBeaconFrontend.Owner control) (shell : PqxdhRecordLiftInterface.BeaconShell)
      (kernel : ratchet.concrete.ConcreteRatchetKernel) (capability : agreement.BeaconAgreement),
      after.1.2.beacons[0]? = some owner ∧
      after.1.2.server.world.world.1.owners[owner.worldOwner]? = some (.established shell kernel) ∧
      ratchet.refined.ValidRefined kernel.refined ∧ kernel.refined.control.receive_cache.len.val = 0 ∧
      shell.control.server_binding = capability.candidate.server_binding ∧
      shell.associatedData = capability.binding.associated_data := by
  obtain ⟨_application, _owner, _established, _server, _peer, _shell, _kernel, appReply, _⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen.finish_callback sharedTag hmac bounds created reached
      prefixSupported response responseReply after supported
  obtain ⟨receipt⟩ := build_receipt sharedTag hmac bounds created reached prefixSupported
  have responseEq : response = ⟨receipt.encoded, 1#u64⟩ := Option.some.inj (responseReply.symm.trans receipt.reply)
  subst response
  rw [receipt.decoded] at supported
  change after ∈ support (((RegistrationNativePlatformExperiment.liftNative
      (RegistrationNativePlatformMldsaProgram.coins (Platform := Unit))
      (RegistrationNativeExperiment.beacon (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created
        (RegistrationNativePlatformBeaconFinish.finish (taggedSetup sharedTag hmac) control wire 0
          (some (RegistrationNativeWire.responsePacket receipt.response))))).run reached.1.2).run reached.2) at supported
  have nativeSupported := RegistrationNativePlatformHashReceipt.native_support
    (RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)) _ after.1 reached.2 after.2 supported
  rw [RegistrationNativeFinishLifetime.complete (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created
    wire 0 receipt.owner receipt.pending receipt.oneTime (some (RegistrationNativeWire.responsePacket receipt.response))
    reached.1.2 receipt.found receipt.phase receipt.ready, support_map] at nativeSupported
  obtain ⟨bodyResult, bodyCalled, postEq⟩ := nativeSupported
  have replyEq : RegistrationNativeFinishTerminalTree.bytes bodyResult.1.1 = after.1.1 := congrArg Prod.fst postEq
  obtain ⟨completed, returned⟩ : ∃ completed, bodyResult.1.1 = .ok (.finished (some completed)) := by
    rw [appReply] at replyEq
    revert replyEq
    cases bodyResult.1.1 with
    | ok value => cases value with
      | rejected => simp [RegistrationNativeFinishTerminalTree.bytes]
      | finished value => cases value with
        | none => simp [RegistrationNativeFinishTerminalTree.bytes]
        | some completed => exact fun _ => ⟨completed, rfl⟩
    | fail error => simp [RegistrationNativeFinishTerminalTree.bytes]
    | div => simp [RegistrationNativeFinishTerminalTree.bytes]
  let initial : RegistrationNativeMldsaShared.Local n Unit control :=
    (reached.1.2.beacons, (RegistrationWorldAgreementCompiler.erase reached.1.2.server.world, reached.1.2))
  have lowered : (bodyResult.1.1, (reached.1.2.beacons, (bodyResult.1.2, bodyResult.2))) ∈ support
      ((RegistrationNativeMldsaShared.lower (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created
        (direct sharedTag hmac receipt.pending (RegistrationNativeWire.responsePacket receipt.response)
          receipt.owner receipt.oneTime)).run initial) := by
    rw [← body_direct]
    change (bodyResult.1.1, (reached.1.2.beacons, (bodyResult.1.2, bodyResult.2))) ∈ support
      ((fun inner : ((RustM RegistrationNativeFinishFactor.Ending × Owners) × Env) × Native =>
        (inner.1.1.1, (inner.1.1.2, (inner.1.2, inner.2)))) <$>
        (simulateQ (RegistrationNativeExperiment.trusted (taggedSetup sharedTag hmac) checks
          (taggedRepresentation sharedTag hmac) created control)
          (((RegistrationNativeBeaconPhaseCommutation.lift (source := control)
            (RegistrationNativeFinishFactor.body (taggedSetup sharedTag hmac) wire receipt.pending
              (.Some (RegistrationNativeWire.responsePacket receipt.response)) receipt.owner receipt.oneTime)).run
              reached.1.2.beacons).run (RegistrationWorldAgreementCompiler.erase reached.1.2.server.world))).run reached.1.2)
    rw [RegistrationNativeBeaconPhaseCommutation.lift_run]
    simp only [simulateQ_map, StateT.run_map, Functor.map_map, support_map]
    exact ⟨bodyResult, bodyCalled, rfl⟩
  rw [returned] at lowered
  obtain ⟨capability, recordBefore, recordAfter, reply, recordCalled, collapsed⟩ := direct_record sharedTag hmac created
    receipt.pending (RegistrationNativeWire.responsePacket receipt.response) receipt.owner receipt.oneTime initial _ completed lowered
  have recordOk : reply = .ok (.Ok completed) := by
    revert collapsed
    cases reply with
    | ok value => cases value with
      | Ok value => simp [RegistrationNativeFinishFactor.collapse]
      | Err value => simp [RegistrationNativeFinishFactor.collapse]
    | fail error => simp [RegistrationNativeFinishFactor.collapse]
    | div => simp [RegistrationNativeFinishFactor.collapse]
  have executed := RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.native_record sharedTag hmac created
    capability recordBefore recordAfter reply recordCalled
  obtain ⟨_, serverBinding, associated⟩ := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishExecutor.executor_completed
    _ _ capability _ _ executed completed recordOk
  have valid := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishExecutor.executor_valid
    _ _ capability _ _ executed completed recordOk
  have afterNative := (congrArg Prod.snd postEq).symm
  simp only [returned, RegistrationNativeFinishTerminalTree.after] at afterNative
  have bodyOwners := RegistrationNativeFinishBodySafety.raw_owners (taggedSetup sharedTag hmac) checks
    (taggedRepresentation sharedTag hmac) created wire receipt.pending (.Some (RegistrationNativeWire.responsePacket receipt.response))
    receipt.owner receipt.oneTime (RegistrationWorldAgreementCompiler.erase reached.1.2.server.world) reached.1.2 bodyResult bodyCalled
  have ready : PqxdhRecordLiftWorld.BeaconReady
      (RegistrationNativeFinishTerminalTree.assemble reached.1.2.beacons bodyResult.1.2 bodyResult.2).server.world.world.1
      receipt.owner.worldOwner := by
    change bodyResult.2.server.world.world.1.owners[receipt.owner.worldOwner]? = some (.inactive .initSent)
    rw [bodyOwners]
    exact receipt.ready
  refine ⟨{receipt.owner with phase := .established ⟨completed.control, completed.binding, completed.application⟩},
    ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩, completed.kernel, capability,
    ?_, ?_, valid.1, valid.2, serverBinding, associated⟩
  · rw [afterNative]
    exact RegistrationNativeFinishTerminal.installed_owner 0 receipt.owner completed _ receipt.found
  · rw [afterNative]
    exact RegistrationNativeFinishTerminal.installed_world 0 receipt.owner completed _ ready

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishBeacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishBeacon.finish_beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishBeacon.finish_beacon
