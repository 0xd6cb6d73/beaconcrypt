-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishOpened
/-! The residual Finish facts of the receive-ahead session, proved on the actual typed Finish of the honest fixture. The Finish body authenticates the response (the accepted response keeps the pending Beacon control), runs agreement (the capability's Server binding is the accepted expected Server binding and its session binding is the accepted binding) and opens the first record (the completed Beacon carries the capability's Server binding and associated data). The extended Build receipt says the pending expected Server key ID and the World Server's sender are both the created Server's metadata sender, and the installed Server peer's metadata is the associated data of the Build's initial binding, which response authentication completes identically on the Beacon side (`FinishOpenAux.ad_agreement`). The Finish keeps the World Server. Together: after the Finish, the Server's sender is the key ID pinned by the installed Beacon shell, and the shell's associated data has the same bytes as the Server peer's metadata. The Finish body walk re-derives the private `FinishOpen.authentication_shape` and `agreement_root` steps from public definitions. This holds for every shared KEM tag, HMAC and fresh bounds and adds no premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualFinish
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken (createdOutcomes)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (credential)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishOpened (Residual)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualReceipt (build_ext_receipt)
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
local notation "Local" => RegistrationNativeMldsaShared.Local n Unit control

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

/-- Every reached response authentication returns the accepted response of the pending Beacon (re-derived from the private `FinishOpen.authentication_shape`). -/
private theorem authentication_shape (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (pending : registration.BeaconPending) (packet : registration.ResponsePacket)
    (before after : Local) (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (supported : (reply, after) ∈ support ((RegistrationNativeMldsaShared.lower (taggedSetup sharedTag hmac) checks
      (taggedRepresentation sharedTag hmac) created
      (simulateQ (RegistrationNativeBeaconFrontend.authentication (taggedSetup sharedTag hmac) control)
        (RegistrationResponseExecutor.begin pending (.Some packet)))).run before)) :
    ∃ digest, reply = .ok (.Ok (RegistrationResponseExecutor.acceptedResponse pending packet digest)) := by
  simp only [RegistrationNativeMldsaShared.lower, StateT.run, support_map] at supported
  obtain ⟨raw, called, same⟩ := supported
  have original : raw.1 ∈ support
      (((simulateQ (RegistrationNativeBeaconFrontend.authentication (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
        (taggedSetup sharedTag hmac) control) (RegistrationResponseExecutor.begin pending (.Some packet))).run before.1).run before.2.1) := by
    apply OracleComp.support_simulateQ_run'_subset
      (RegistrationNativeExperiment.trusted (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created control) _ before.2.2
    rw [StateT.run'_eq, support_map]
    exact ⟨raw, called, rfl⟩
  obtain ⟨request, adRequest, exactProgram⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlResponseAuthentication.program
      (n := n) (Auxiliary := RegistrationServerRoleBackend.State) (taggedSetup sharedTag hmac) pending packet
  rw [exactProgram] at original
  simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at original
  obtain ⟨middle, _hashed, last, _adHashed, normal⟩ := original
  exact ⟨last.1.1, (congrArg (fun value => value.1) same).symm.trans
    (congrArg (fun value => value.1.1) normal)⟩

/-- A successful lowered Finish body authenticates to the accepted response of the pending Beacon, completes agreement on that accepted response with some capability, and opens the first record of that same capability. -/
private theorem direct_phases (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (pending : registration.BeaconPending) (packet : registration.ResponsePacket)
    (owner : RegistrationNativeBeaconFrontend.Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (before after : Local) (completed : registration.CompletedBeacon)
    (supported : (.ok (.finished (some completed)), after) ∈ support ((RegistrationNativeMldsaShared.lower (taggedSetup sharedTag hmac) checks
      (taggedRepresentation sharedTag hmac) created (direct sharedTag hmac pending packet owner oneTime)).run before)) :
    ∃ (digest : CtxRomAuth.CtxDigest) (authAt : Local) (capability : agreement.BeaconAgreement) (agreeAt recordAfter : Local)
      (reply : RustM RegistrationBeaconRecordExecutor.Result),
      (.ok (.Ok (RegistrationResponseExecutor.acceptedResponse pending packet digest)), authAt) ∈ support
        ((RegistrationNativeMldsaShared.lower (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created
          (simulateQ (RegistrationNativeBeaconFrontend.authentication (taggedSetup sharedTag hmac) control)
            (RegistrationResponseExecutor.begin pending (.Some packet)))).run before) ∧
      (.ok (.BeaconComplete capability), agreeAt) ∈ support
        ((RegistrationNativeMldsaShared.lower (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created
          (simulateQ (RegistrationNativeBeaconFrontend.agreement (taggedSetup sharedTag hmac) owner oneTime)
            (RegistrationAgreementExecutor.beacon (RegistrationResponseExecutor.acceptedResponse pending packet digest)))).run authAt) ∧
      (reply, recordAfter) ∈ support ((RegistrationNativeMldsaShared.lower (taggedSetup sharedTag hmac) checks
        (taggedRepresentation sharedTag hmac) created
        (simulateQ (RegistrationNativeBeaconFrontend.record (taggedSetup sharedTag hmac) wire)
          (RegistrationBeaconRecordExecutor.begin capability))).run agreeAt) ∧
      RegistrationNativeFinishFactor.collapse reply = .ok (some completed) := by
  unfold direct at supported
  rw [RegistrationNativeResponseAuthentication.lower_bind] at supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨authReply, authAt⟩, authCalled, following⟩ := supported
  obtain ⟨digest, authEq⟩ := authentication_shape sharedTag hmac created pending packet before authAt authReply authCalled
  subst authEq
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
  obtain ⟨⟨agreeReply, agreeAt⟩, agreeCalled, remaining⟩ := following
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
      exact ⟨digest, authAt, capability, agreeAt, recordAfter, reply, authCalled, agreeCalled, called, congrArg Prod.fst same⟩

/-- On every supported actual typed Finish of the fixture prefix, the World Server's sender equals the Server key ID pinned by the installed Beacon shell, and the shell's associated data has the same bytes as the Server peer's metadata. -/
theorem finish_residual (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (created : Created) (reached : ((Option Response × Ledger) × Native) × Unit)
    (prefixSupported : some (created, reached) ∈ support (createdOutcomes (n := n) sharedTag hmac bounds))
    (response : Response) (responseReply : reached.1.1.1 = some response)
    (after : (RustM (Option Pqxdh.Bytes) × Native) × Unit)
    (supported : after ∈ support (((implementation sharedTag hmac created credential
      (.inr (.finish 0 (RegistrationNativeWire.readResponse wire response.serialized)))).run reached.1.2).run reached.2)) :
    Residual after.1.2 := by
  obtain ⟨_application, _owner, _established, _server, _peer, _shell, _kernel, appReply, _⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen.finish_callback sharedTag hmac bounds created reached
      prefixSupported response responseReply after supported
  obtain ⟨ext⟩ := build_ext_receipt sharedTag hmac bounds created reached prefixSupported
  have ordinary : some reached ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration.outcomes (n := n) sharedTag hmac bounds) := by
    rw [← RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken.created_outcomes, support_map]
    exact ⟨some (created, reached), prefixSupported, rfl⟩
  obtain ⟨prefixResult, prefixReturned, _built, prefixOwner, prefixPending, _prefixOneTime, _pair, prefixFound, prefixPhase,
    coherent, _prekey, _row, _publicKey⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration.prefix_reached sharedTag hmac bounds (some reached) ordinary
  have prefixEq : prefixResult = reached := (Option.some.inj prefixReturned).symm
  subst prefixResult
  have ownerEq : prefixOwner = ext.receipt.owner := Option.some.inj (prefixFound.symm.trans ext.receipt.found)
  subst prefixOwner
  have pendingEq : prefixPending = ext.receipt.pending :=
    (RegistrationNativeBeaconFrontend.Phase.initSent.inj (prefixPhase.symm.trans ext.receipt.phase)).1
  subst prefixPending
  have responseEq : response = ⟨ext.receipt.encoded, 1#u64⟩ := Option.some.inj (responseReply.symm.trans ext.receipt.reply)
  subst response
  rw [ext.receipt.decoded] at supported
  change after ∈ support (((RegistrationNativePlatformExperiment.liftNative
      (RegistrationNativePlatformMldsaProgram.coins (Platform := Unit))
      (RegistrationNativeExperiment.beacon (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created
        (RegistrationNativePlatformBeaconFinish.finish (taggedSetup sharedTag hmac) control wire 0
          (some (RegistrationNativeWire.responsePacket ext.receipt.response))))).run reached.1.2).run reached.2) at supported
  have nativeSupported := RegistrationNativePlatformHashReceipt.native_support
    (RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)) _ after.1 reached.2 after.2 supported
  rw [RegistrationNativeFinishLifetime.complete (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created
    wire 0 ext.receipt.owner ext.receipt.pending ext.receipt.oneTime (some (RegistrationNativeWire.responsePacket ext.receipt.response))
    reached.1.2 ext.receipt.found ext.receipt.phase ext.receipt.ready, support_map] at nativeSupported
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
  let initial : Local := (reached.1.2.beacons, (RegistrationWorldAgreementCompiler.erase reached.1.2.server.world, reached.1.2))
  have lowered : (bodyResult.1.1, (reached.1.2.beacons, (bodyResult.1.2, bodyResult.2))) ∈ support
      ((RegistrationNativeMldsaShared.lower (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created
        (direct sharedTag hmac ext.receipt.pending (RegistrationNativeWire.responsePacket ext.receipt.response)
          ext.receipt.owner ext.receipt.oneTime)).run initial) := by
    rw [← body_direct]
    change (bodyResult.1.1, (reached.1.2.beacons, (bodyResult.1.2, bodyResult.2))) ∈ support
      ((fun inner : ((RustM RegistrationNativeFinishFactor.Ending × Owners) × Env) × Native =>
        (inner.1.1.1, (inner.1.1.2, (inner.1.2, inner.2)))) <$>
        (simulateQ (RegistrationNativeExperiment.trusted (taggedSetup sharedTag hmac) checks
          (taggedRepresentation sharedTag hmac) created control)
          (((RegistrationNativeBeaconPhaseCommutation.lift (source := control)
            (RegistrationNativeFinishFactor.body (taggedSetup sharedTag hmac) wire ext.receipt.pending
              (.Some (RegistrationNativeWire.responsePacket ext.receipt.response)) ext.receipt.owner ext.receipt.oneTime)).run
              reached.1.2.beacons).run (RegistrationWorldAgreementCompiler.erase reached.1.2.server.world))).run reached.1.2)
    rw [RegistrationNativeBeaconPhaseCommutation.lift_run]
    simp only [simulateQ_map, StateT.run_map, Functor.map_map, support_map]
    exact ⟨bodyResult, bodyCalled, rfl⟩
  rw [returned] at lowered
  obtain ⟨digest, authAt, capability, agreeAt, recordAfter, reply, authCalled, agreeCalled, recordCalled, collapsed⟩ :=
    direct_phases sharedTag hmac created ext.receipt.pending (RegistrationNativeWire.responsePacket ext.receipt.response)
      ext.receipt.owner ext.receipt.oneTime initial _ completed lowered
  have recordOk : reply = .ok (.Ok completed) := by
    revert collapsed
    cases reply with
    | ok value => cases value with
      | Ok value => simp [RegistrationNativeFinishFactor.collapse]
      | Err value => simp [RegistrationNativeFinishFactor.collapse]
    | fail error => simp [RegistrationNativeFinishFactor.collapse]
    | div => simp [RegistrationNativeFinishFactor.collapse]
  have executed := RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.native_record sharedTag hmac created
    capability agreeAt recordAfter reply recordCalled
  obtain ⟨_, serverBinding, associated⟩ := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishExecutor.executor_completed
    _ _ capability _ _ executed completed recordOk
  have acceptedCoherent := RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.accepted_coherent
    ext.receipt.pending (RegistrationNativeWire.responsePacket ext.receipt.response) digest coherent
  obtain ⟨input, _atRoot, original, _collected, _fields, prepared, literal, _afterEq⟩ :=
    RegistrationNativeBeaconAgreementInputReceipt.local_cut (taggedSetup sharedTag hmac) checks
      (taggedRepresentation sharedTag hmac) created ext.receipt.owner ext.receipt.oneTime _ acceptedCoherent capability authAt agreeAt agreeCalled
  have shape := PqxdhSurface.beacon_prepare_finish_success_shape _ input.finishInputs original prepared
  have pinned : capability.candidate.server_binding =
      (RegistrationResponseExecutor.acceptedResponse ext.receipt.pending (RegistrationNativeWire.responsePacket ext.receipt.response) digest).control.expected_server_binding := by
    simpa only [literal] using shape.2.1
  have bindingEq : capability.binding =
      (RegistrationResponseExecutor.acceptedResponse ext.receipt.pending (RegistrationNativeWire.responsePacket ext.receipt.response) digest).binding :=
    congrArg agreement.BeaconAgreement.binding literal
  have extension : RegistrationNativeWorldCache.cache reached.1.2 ≤ (RegistrationNativeMldsaShared.project initial).2 :=
    fun _ _ found => found
  have authGrowth := RegistrationNativePlatformAdAgreement.lower_cache (taggedSetup sharedTag hmac) checks
    (taggedRepresentation sharedTag hmac) created _ initial authAt _ authCalled
  have sameAd := RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.ad_agreement sharedTag hmac created reached
    ext.receipt initial authAt _ authCalled (extension.trans authGrowth)
  have afterNative := (congrArg Prod.snd postEq).symm
  simp only [returned, RegistrationNativeFinishTerminalTree.after] at afterNative
  have bodyOwners := RegistrationNativeFinishBodySafety.raw_owners (taggedSetup sharedTag hmac) checks
    (taggedRepresentation sharedTag hmac) created wire ext.receipt.pending (.Some (RegistrationNativeWire.responsePacket ext.receipt.response))
    ext.receipt.owner ext.receipt.oneTime (RegistrationWorldAgreementCompiler.erase reached.1.2.server.world) reached.1.2 bodyResult bodyCalled
  have ready : PqxdhRecordLiftWorld.BeaconReady
      (RegistrationNativeFinishTerminalTree.assemble reached.1.2.beacons bodyResult.1.2 bodyResult.2).server.world.world.1
      ext.receipt.owner.worldOwner := by
    change bodyResult.2.server.world.world.1.owners[ext.receipt.owner.worldOwner]? = some (.inactive .initSent)
    rw [bodyOwners]
    exact ext.receipt.ready
  have frame := RegistrationNativePlatformSdkServerFrame.finish_after 0 ext.receipt.owner
    (RegistrationResponse.abortedState ext.receipt.pending) (.ok (.finished (some completed))) reached.1.2.beacons bodyResult.1.2 bodyResult.2
  have bodyFrame := RegistrationNativePlatformSdkServerFrame.finish_tree (taggedSetup sharedTag hmac) checks
    (taggedRepresentation sharedTag hmac) created wire ext.receipt.pending (some (RegistrationNativeWire.responsePacket ext.receipt.response))
    ext.receipt.owner ext.receipt.oneTime reached.1.2 bodyResult bodyCalled
  have serverAfter : after.1.2.server.world.world.1.server = some ext.receipt.server := by
    rw [afterNative]
    exact (congrArg RegistrationNativePlatformSdkServerFrame.ServerImage.records (frame.trans bodyFrame)).trans ext.receipt.installed
  have senderEq : ext.receipt.server.sender = completed.control.server_binding.identity_key_id :=
    ext.sender.trans (ext.expected.symm.trans
      (congrArg pqxdh.ServerBinding.identity_key_id (serverBinding.trans pinned).symm))
  have adEq : completed.binding.associated_data = ext.receipt.peer.metadata :=
    associated.trans ((congrArg session.CompletedRegistrationBinding.associated_data bindingEq).trans
      (sameAd.2.symm.trans ext.associated.symm))
  refine ⟨ext.receipt.server, ext.receipt.peer, {ext.receipt.owner with phase := .established ⟨completed.control, completed.binding, completed.application⟩},
    ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩, completed.kernel,
    serverAfter, ext.receipt.peerFound, ?_, ?_, senderEq, congrArg PqxdhRefinement.absBytes adEq⟩
  · rw [afterNative]
    exact RegistrationNativeFinishTerminal.installed_owner 0 ext.receipt.owner completed _ ext.receipt.found
  · rw [afterNative]
    exact RegistrationNativeFinishTerminal.installed_world 0 ext.receipt.owner completed _ ready

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualFinish.finish_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualFinish.finish_residual
