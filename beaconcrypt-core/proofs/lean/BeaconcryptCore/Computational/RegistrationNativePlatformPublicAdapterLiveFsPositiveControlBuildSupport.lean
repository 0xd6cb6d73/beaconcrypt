-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBuildSource
/-! Actual H completion support has an exact original Local/platform preimage at the same input and reached states. This support transport retains the original reply, actual pending material and opaque kernel and does not supply success or an initialized-source promise. -/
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
section General
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (credential : RegistrationNativeMldsa.Credential source)
variable [primitives : AdapterSealPrimitive.Operations]
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
variable (erased : commitment.CommitmentTranscript)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- Every supported actual H suffix has an original complete source reply and exact reached Local/platform state preimage. -/
theorem completion_local_support (root : PqxdhSecretInputKdf.RootOutput)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)
    (before : StateH n source P KemSK)
    (result : RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
        (sealingH setup codec view failure allocation) (recordHashH setup codec erased)
        (writeRecordH helper) (signingH credential) (encodeResponseH writer) installKernelH control pending).run before))) :
    let sourceWork := RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.complete
      (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation)
      (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased)
      (RegistrationNativePlatformSourceBuild.write helper)
      (RegistrationNativePlatformServerCompletion.outgoing RegistrationNativePlatformMldsaProgram.coins (RegistrationNativeMldsa.owned source credential))
      (RegistrationNativePlatformServerCompletion.capability RegistrationNativePlatformMldsaProgram.coins)
      (RegistrationNativePlatformSourceBuild.encode writer) control
      (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native (renderKernel setup.source root) pending)
    let previous := projW setup.source root before
    ∃ actual ∈ support ((sourceWork.run previous.1.1.1.server.world).run previous.1.1.2),
      actual.1.1 = result.1 ∧
      actual.1.2 = (projW setup.source root result.2).1.1.1.server.world ∧
      actual.2 = (projW setup.source root result.2).1.1.2 := by
  have mapped : (result.1, projW setup.source root result.2) ∈ support
      (Prod.map id (projW setup.source root) <$> simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
          (sealingH setup codec view failure allocation) (recordHashH setup codec erased)
          (writeRecordH helper) (signingH credential) (encodeResponseH writer) installKernelH control pending).run before)) := by
    simpa only [support_map] using
      (show (result.1, projW setup.source root result.2) ∈ Prod.map id (projW setup.source root) '' support
        (simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
            (sealingH setup codec view failure allocation) (recordHashH setup codec erased)
            (writeRecordH helper) (signingH credential) (encodeResponseH writer) installKernelH control pending).run before)) from
        ⟨result, supported, rfl⟩)
  rw [completion_any_world_source setup codec credential view failure allocation erased helper writer
    root world stop control pending before] at mapped
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byteLocalWork, StateT.run, support_map] at mapped
  obtain ⟨actual, member, same⟩ := mapped
  exact ⟨actual, member, congrArg Prod.fst same,
    congrArg (fun value => value.2.1.1.1.server.world) same,
    congrArg (fun value => value.2.1.1.2) same⟩

end General

section Control
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
variable {n : Nat}
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source

private theorem control_sealing_eq {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) :
    RegistrationNativePlatformSourceSeal.sealing (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
      RegistrationNativePlatformMldsaProgram.coins
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
      codec RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.keyView ()
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation =
    RegistrationNativePlatformSourceSeal.sealing (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
      RegistrationNativePlatformMldsaProgram.coins
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup controlHmac)
      codec RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.keyView ()
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation := by
  rfl

private theorem control_record_hash_eq {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) :
    RegistrationNativePlatformSourceSeal.hash (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
      (m := StateT Unit ProbComp) RegistrationNativePlatformMldsaProgram.coins
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
      codec RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.erased =
    RegistrationNativePlatformSourceSeal.hash (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
      (m := StateT Unit ProbComp) RegistrationNativePlatformMldsaProgram.coins
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup controlHmac)
      codec RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.erased := by
  rfl

/-- Every supported actual control Runtime suffix succeeds from its own concrete pending and source admission fields, retaining the reached H state. -/
theorem control_completion_success
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (owned : initial.credential = credential)
    (root : PqxdhSecretInputKdf.RootOutput)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (current : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)
    (header : Array U8 8#usize)
    (one : pending.state.application.val.length = 1)
    (context : pending.context.plaintext = pending.state.application)
    (prefixed : pending.context.prefix = .Some header) (raw : pending.context.encoding = .Raw)
    (matching : pending.state.binding.server_pin.public_key = initial.credential.publicKey)
    (allocated : pqxdh.server_next_key_id current = .ok (.Ok pending.state.candidate.key_id))
    (nextId : pending.state.candidate.next_state.last_key_id = pending.state.candidate.key_id)
    (before : StateH n control Unit Unit) (selected : PqxdhRecordLiftWorld.Server)
    (found : (projW (controlRuntime initial prepared).setup.source root before).1.1.1.server.world.world.1.server = some selected)
    (vacant : selected.records.server.peers pending.state.candidate.key_id = none)
    (result : RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × StateH n control Unit Unit) :
    let cfg := controlRuntime initial prepared
    result ∈ support (simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
      ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
        (sealingH cfg.setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire)) cfg.view cfg.failure cfg.allocation)
        (recordHashH cfg.setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire)) cfg.erased) (writeRecordH cfg.helper)
        (signingH cfg.credential) (encodeResponseH cfg.writer) installKernelH current pending).run before)) →
    ∃ published, result.1 = .ok (.Ok published) ∧ published.control = pending.state.candidate.next_state ∧
      published.key_id = pending.state.candidate.key_id := by
  dsimp only
  intro supported
  obtain ⟨actual, member, reply, _local, _platform⟩ :=
    (let cfg := controlRuntime initial prepared
     completion_local_support cfg.setup
       (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
       cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer
       root world stop current pending before result supported)
  obtain ⟨published, returned, committed, identifier, _current, _peer, _found, _installed⟩ :=
    (let cfg := controlRuntime initial prepared
     control_source_complete_aead
       (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire)) current
       (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native (renderKernel cfg.setup.source root) pending)
       header one context prefixed raw (by simpa only [RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native, owned] using matching) allocated nextId
       (projW cfg.setup.source root before).1.1.1.server.world selected found vacant
       (projW cfg.setup.source root before).1.1.2 actual
       (by
         dsimp only [cfg, controlRuntime, RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime,
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration,
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration] at member
         convert member using 1
         rw [← control_sealing_eq, ← control_record_hash_eq]
         dsimp only [cfg, controlRuntime, RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime,
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration,
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration,
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation,
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.allocateJoin,
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.erased,
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame,
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePackets]
         unfold RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.allocateJoin
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePackets
         rw [owned]))
  exact ⟨published, reply.symm.trans returned, committed, identifier⟩

end Control

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.completion_local_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.completion_local_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_completion_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_completion_success
