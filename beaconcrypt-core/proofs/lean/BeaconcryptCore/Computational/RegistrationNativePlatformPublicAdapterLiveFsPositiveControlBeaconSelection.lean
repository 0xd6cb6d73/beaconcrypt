-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlProviderRows
/-! The selected Beacon handle is derived from its actual cold Create owner, and its same generated row is retained through the genuine Bundle, Accept and Build prefix. These local support facts do not replace the original packet, owner or provider execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source)
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
variable {n : Nat}

/-- The actual owner appended by the same cold raw Create has selected private handle zero, derived from its structural slot rather than public-key bytes. -/
theorem control_created_owner_handle
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (impl : QueryImpl CellSpec ProbComp) (index parsed : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (reply : Option Nat × List (Option CellService.Handle))
    (after : StateH n source Unit Unit) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (supported : (reply, after) ∈ support (simulateQ impl
      ((lowH (controlRuntime initial controlPrepared) index parsed
        (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run
          (cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())))))
    (found : after.1.1.beacons[(cold (KemSK := Unit)
      (RegistrationNativeKemServerState.project initial.state, ())).1.1.beacons.length]? = some owner) :
    owner.kemHandle = 0 := by
  obtain ⟨_reply, ⟨identity, scalar, worldOwner, owners⟩, _provider⟩ :=
    control_raw_create_pool initial impl index parsed edPin mlPin keyId (reply, after) supported
  rw [owners, List.getElem?_concat_length] at found
  have same := Option.some.inj found
  exact (congrArg (fun actual => actual.kemHandle) same).symm

/-- The same actual cold Create/Bundle/Accept/Build sequence retains its generated row zero, with all intermediate states and every original interpreter fixed. -/
theorem control_built_selected_row
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (root : PqxdhSecretInputKdf.RootOutput)
    (index parsedCreate parsedBundle owner : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (createdReply : Option Nat × List (Option CellService.Handle))
    (createdAfter published : StateH n source Unit Unit)
    (bundledReply : Option Pqxdh.Bytes × List (Option CellService.Handle))
    (packet : registration.InitPacket) (exposed : Bool)
    (acceptedReply : RustM (Option Nat) × List (Option CellService.Handle))
    (accepted built : StateH n source Unit Unit)
    (handle : Nat) (application : Option (Slice U8)) (buildReply : RustM (Option (U64 × alloc.vec.Vec U8)))
    (created : (createdReply, createdAfter) ∈ support (simulateQ
      (CellService.impl (controlRuntime initial controlPrepared).setup.source world stop + CellService.coins)
      ((lowH (controlRuntime initial controlPrepared) index parsedCreate
        (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run
          (cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())))))
    (bundled : (bundledReply, published) ∈ support (simulateQ
      (CellService.impl (controlRuntime initial controlPrepared).setup.source world stop + CellService.coins)
      ((lowH (controlRuntime initial controlPrepared) index parsedBundle (.inl (.inr (.bundle owner)))).run createdAfter)))
    (acceptedSupport : (acceptedReply, accepted) ∈ support (simulateQ
      (CellService.impl (controlRuntime initial controlPrepared).setup.source world stop + CellService.coins)
      ((acceptH (controlRuntime initial controlPrepared).setup (controlRuntime initial controlPrepared).checks
        (controlRuntime initial controlPrepared).representation (controlRuntime initial controlPrepared).created.seed
        (controlRuntime initial controlPrepared).selected (controlRuntime initial controlPrepared).pairs
        (controlRuntime initial controlPrepared).publicKey (controlRuntime initial controlPrepared).challenge
        exposed (controlRuntime initial controlPrepared).reserveRegistration index packet).run published)))
    (builtSupport : (buildReply, built) ∈ support (simulateQ
      (CellService.impl (controlRuntime initial controlPrepared).setup.source world stop + CellService.coins)
      ((buildH (controlRuntime initial controlPrepared).setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire
          (controlRuntime initial controlPrepared).wire))
        (controlRuntime initial controlPrepared).credential (controlRuntime initial controlPrepared).view
        (controlRuntime initial controlPrepared).failure (controlRuntime initial controlPrepared).allocation
        (controlRuntime initial controlPrepared).erased (controlRuntime initial controlPrepared).reservePeer
        (controlRuntime initial controlPrepared).helper (controlRuntime initial controlPrepared).writer
        handle application).run accepted))) :
    (keyRowsH built)[0]? = some (PqxdhHypothesisWitness.zeroKemKey, ()) := by
  let cfg := controlRuntime initial controlPrepared
  let cells := CellService.impl cfg.setup.source world stop + CellService.coins
  have publication := control_raw_publication_pool initial cells index parsedCreate parsedBundle owner
    edPin mlPin keyId createdReply createdAfter published bundledReply created bundled
  have acceptedRows := accept_interpreted_key_rows cfg exposed index packet cells published
    (acceptedReply, accepted) acceptedSupport
  have builtProvider := build_provider_view cfg world stop root handle application accepted
    (buildReply, built) builtSupport
  have rows : keyRowsH built = keyRowsH published :=
    (congrArg (fun provider => provider.1.keys) builtProvider).trans acceptedRows
  rw [rows]
  change (providerView published).1.keys[0]? = _
  rw [publication]
  rfl

/-- Actual current-owner metadata retains the same private selected handle of the same cold-created owner; public bytes are never inverted. -/
theorem control_current_owner_handle
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (impl : QueryImpl CellSpec ProbComp) (index parsed : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (reply : Option Nat × List (Option CellService.Handle))
    (after : StateH n source Unit Unit) (owner current : RegistrationNativeBeaconFrontend.Owner source)
    (supported : (reply, after) ∈ support (simulateQ impl
      ((lowH (controlRuntime initial controlPrepared) index parsed
        (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run
          (cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())))))
    (found : after.1.1.beacons[(cold (KemSK := Unit)
      (RegistrationNativeKemServerState.project initial.state, ())).1.1.beacons.length]? = some owner)
    (metadata : RegistrationNativeOwnerFields.metadata current = RegistrationNativeOwnerFields.metadata owner) :
    current.kemHandle = 0 :=
  (congrArg (fun actual => actual.kemHandle) metadata).trans
    (control_created_owner_handle initial impl index parsed edPin mlPin keyId reply after owner supported found)

section Frontend
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
variable {mlSource : RegistrationNativeMldsa.Source} {P KemSK Value : Type}

private theorem finish_world_key_rows
    (work : StateT (WorldH n) (OracleComp CellSpec) Value)
    (before : StateH n mlSource P KemSK) (result : Value × StateH n mlSource P KemSK)
    (supported : result ∈ support ((finishNativeH (worldWorkH work)).run before)) :
    keyRowsH result.2 = keyRowsH before := by
  simp only [finishNativeH, StateT.run, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  exact congrArg (fun provider => provider.1.keys) (native_provider_view _ before actual member)

/-- The actual World-only frontend retains exact private key rows through every full owner/environment/observation/H result, for any fixed cell and coin interpreter. -/
theorem frontend_key_rows
    (work : RegistrationNativeBeaconFrontend.M n KemSK mlSource RegistrationServerRoleBackend.State Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work)
    (owners : RegistrationNativeBeaconFrontend.State mlSource) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n mlSource P KemSK)
    (result : ((Value × RegistrationNativeBeaconFrontend.State mlSource) × EnvH) ×
      (List (Option CellService.Handle) × StateH n mlSource P KemSK))
    (impl : QueryImpl CellSpec ProbComp)
    (supported : result ∈ support (simulateQ impl
      ((((frontendObservedH work quiet).run owners).run environment).run before))) :
    keyRowsH result.2.2 = keyRowsH before.2 := by
  apply simulate_observed_key_rows
    (fun query => liftObservedH (finishNativeH (worldWorkH (effectsH query))))
    (fun query state actual member => observed_lift_key_rows _ state actual
      (fun reached called => finish_world_key_rows _ state.2 reached called) member)
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict
      ((work.run owners).run environment) (quiet owners environment)) before result
  exact PqxdhDeploymentEnvironment.support_simulateQ_subset impl _ supported

/-- Present control response preparation reaches its real authenticated result and retains the same generated private rows; the exact original prefix supplies every local quiet law internally. -/
theorem control_prepare_finish_rows_supported {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (pending : registration.BeaconPending)
    (packet : registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (found : owners[index]? = some owner) (phase : owner.phase = .initSent pending oneTime)
    (impl : QueryImpl CellSpec ProbComp) :
    ∃ digest, ∃ result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK),
      result ∈ support (simulateQ impl
        ((((prepareFinishH setup index (some packet)).run owners).run environment).run before)) ∧
      result.1.1.1 = .authenticated owner oneTime (RegistrationResponseExecutor.acceptedResponse pending packet digest) ∧
      keyRowsH result.2.2 = keyRowsH before.2 := by
  let aborted : pqxdh.BeaconAborted := ⟨pending.control.expected_server_binding.identity_key_id⟩
  let prefixWork : BM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM RegistrationResponseExecutor.ResponseResult) := frontendObservedH
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare setup index pending aborted (some packet))
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted (some packet))
  obtain ⟨middle, called⟩ := OracleComp.support_nonempty
    (simulateQ impl ((((prefixWork.run owners).run environment).run before)))
  obtain ⟨digest, accepted⟩ := control_response_prefix_reply setup index pending aborted packet owners environment
    before middle impl called
  have rows := frontend_key_rows
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare setup index pending aborted (some packet))
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted (some packet))
    owners environment before middle impl called
  refine ⟨digest, (((.authenticated owner oneTime (RegistrationResponseExecutor.acceptedResponse pending packet digest),
    middle.1.1.2), middle.1.2), middle.2), ?_, rfl, rows⟩
  rw [prepare_finish_active_run setup index owner oneTime pending packet owners environment before found phase]
  simp only [prepareActiveH, StateT.run_bind, simulateQ_bind, mem_support_bind_iff]
  refine ⟨middle, called, ?_⟩
  rw [accepted]
  simp only [prepareChoiceH, StateT.run_pure, simulateQ_pure, mem_support_pure_iff]

end Frontend

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_created_owner_handle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_created_owner_handle
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_built_selected_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_built_selected_row
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_owner_handle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_owner_handle
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_key_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_key_rows
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_finish_rows_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_finish_rows_supported
