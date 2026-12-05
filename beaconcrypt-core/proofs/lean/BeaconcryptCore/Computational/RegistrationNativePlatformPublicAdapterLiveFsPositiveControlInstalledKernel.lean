-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlRegisteredBookkeeping
/-! Actual successful typed installation stores the supplied opaque kernel in the same reached Server peer. Original suffix payload maps retain that kernel before the final install; no byte-rendering inverse or setup equality is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private theorem installed_world_kernel (key : U64) (binding : PqxdhRecordLiftInterface.PeerBinding)
    (kernel : KernelH) (before : WorldH n)
    (succeeded : (installServerKernelH key binding kernel before).1 = true) :
    ∃ server, (installServerKernelH key binding kernel before).2.server = some server ∧
      server.records.server.peers key = some
        ⟨binding.identity, kernel, binding.associatedArray server.records.server.identity⟩ := by
  cases found : before.server with
  | none => simp [installServerKernelH, chargeKindH, found] at succeeded
  | some server =>
      by_cases vacant : (server.records.server.peers key).isNone
      · let peers := Function.update server.records.server.peers key
          (some ⟨binding.identity, kernel, binding.associatedArray server.records.server.identity⟩)
        let updated := {server with records := {server.records with server := {server.records.server with peers := peers}}}
        refine ⟨updated, ?_, ?_⟩
        · simp only [installServerKernelH, chargeKindH, found, vacant, ite_true]
          rfl
        · simp only [updated, peers, Function.update_self]
      · simp [installServerKernelH, chargeKindH, found, vacant] at succeeded

/-- The SAME actual successful typed install returns the exact stored peer kernel/binding after its administrative charge, for any chosen cell interpreter. -/
theorem install_kernel_success (cells : QueryImpl CellSpec ProbComp)
    (key : U64) (binding : PqxdhRecordLiftInterface.PeerBinding) (kernel : KernelH)
    (before : StateH n source P KemSK) (result : Bool × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells ((installKernelH key binding kernel).run before)))
    (succeeded : result.1 = true) :
    ∃ server, serverStoreH result.2 = some server ∧
      server.records.server.peers key = some
        ⟨binding.identity, kernel, binding.associatedArray server.records.server.identity⟩ := by
  simp only [installKernelH, worldWorkH, nativeWorkH, StateT.run, map_pure, simulateQ_pure] at supported
  have same := OracleComp.eq_of_mem_support_pure _ supported
  cases same
  exact installed_world_kernel key binding kernel before.1.1.server.world.world succeeded

private theorem rust_success_preimage {A B : Type} (change : A → B)
    (outcome : RustM (core.result.Result A pqxdh.ServerState)) (value : B)
    (same : RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust change outcome = .ok (.Ok value)) :
    ∃ before, outcome = .ok (.Ok before) ∧ change before = value := by
  cases outcome with
  | fail error | div => cases same
  | ok actual => cases actual with
    | Err previous => cases same
    | Ok original => exact ⟨original, rfl, by simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
        RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful, RustM.ok.injEq,
        core.result.Result.Ok.injEq] using same⟩

private theorem seal_payload_kernel {J S K : Type} {spec : OracleSpec J}
    (sealing : record_effects.AeadSealRequest → StateT S (OracleComp spec) (RustM AdapterSealNative.Output))
    (hash : commitment.CommitmentTranscript → StateT S (OracleComp spec) RegistrationNativePlatformCommitment.HashReply)
    (writer : record_effects.RecordWriteRequest → StateT S (OracleComp spec) (RustM (core.option.Option (Slice U8))))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending K)
    (response : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K)
    (before after : S)
    (supported : (.ok (.Ok response), after) ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program sealing hash writer pending).run before)) :
    response.kernel = pending.kernel := by
  dsimp only [RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program] at supported
  rw [StateT.run_map] at supported
  obtain ⟨original, _member, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  obtain ⟨native, _returned, mapped⟩ := rust_success_preimage _ _ response (congrArg Prod.fst same).symm
  exact (congrArg (fun value => value.kernel) mapped).symm

private theorem publication_payload_kernel {J S K Encoded : Type} {spec : OracleSpec J}
    (sign : QueryImpl RegistrationSigningShared.Spec (StateT S (OracleComp spec)))
    (encode : registration.SignedResponseView → StateT S (OracleComp spec) (RustM (core.option.Option Encoded)))
    (response : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K)
    (published : RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K Encoded)
    (before after : S)
    (supported : (.ok (.Ok published), after) ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program sign encode response).run before)) :
    published.kernel = response.kernel := by
  rw [RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program, StateT.run_map] at supported
  obtain ⟨original, _member, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  obtain ⟨native, _returned, mapped⟩ := rust_success_preimage _ _ published (congrArg Prod.fst same).symm
  exact (congrArg (fun value => value.kernel) mapped).symm

private theorem insertion_payload_kernel {K Encoded : Type}
    (control : pqxdh.ServerState)
    (published : RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K Encoded)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.Pending K Encoded)
    (same : RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin control published = .ok (.Ok pending)) :
    pending.kernel = published.kernel := by
  obtain ⟨native, _returned, mapped⟩ := rust_success_preimage _ _ pending same
  exact (congrArg (fun value => value.kernel) mapped).symm

private theorem published_from_aead_kernel {J S K Encoded : Type} {spec : OracleSpec J}
    (sealing : record_effects.AeadSealRequest → StateT S (OracleComp spec) (RustM AdapterSealNative.Output))
    (hash : commitment.CommitmentTranscript → StateT S (OracleComp spec) RegistrationNativePlatformCommitment.HashReply)
    (writer : record_effects.RecordWriteRequest → StateT S (OracleComp spec) (RustM (core.option.Option (Slice U8))))
    (sign : QueryImpl RegistrationSigningShared.Spec (StateT S (OracleComp spec)))
    (encode : registration.SignedResponseView → StateT S (OracleComp spec) (RustM (core.option.Option Encoded)))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending K)
    (published : RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K Encoded)
    (before after : S)
    (supported : (.ok (.Ok published), after) ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.fromAead
        sealing hash writer sign encode pending).run before)) :
    published.kernel = pending.kernel := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.fromAead,
    StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨recorded, middle⟩, recordSupport, continued⟩ := supported
  cases recorded with
  | fail error | div =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.continueResult,
        StateT.run_pure, mem_support_pure_iff] at continued
      cases continued
  | ok outcome => cases outcome with
    | Err previous =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.continueResult,
          StateT.run_pure, mem_support_pure_iff] at continued
        cases continued
    | Ok response =>
        exact (publication_payload_kernel sign encode response published middle after continued).trans
          (seal_payload_kernel sealing hash writer pending response before middle recordSupport)

private theorem insertion_program_supported {J S K Encoded : Type} {spec : OracleSpec J}
    (install : U64 → PqxdhRecordLiftInterface.PeerBinding → K → StateT S (OracleComp spec) Bool)
    (control : pqxdh.ServerState)
    (published : RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K Encoded)
    (value : peer.PublishedPeer Encoded) (before after : S)
    (supported : (.ok (.Ok value), after) ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program install control published).run before)) :
    ∃ binding, (true, after) ∈ support ((install value.key_id binding published.kernel).run before) := by
  cases began : RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin control published with
  | fail error | div =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program, began,
        StateT.run_pure, mem_support_pure_iff] at supported
      cases supported
  | ok outcome => cases outcome with
    | Err previous =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program, began,
          StateT.run_pure, mem_support_pure_iff] at supported
        cases supported
    | Ok pending =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program, began,
          StateT.run_bind, mem_support_bind_iff] at supported
        obtain ⟨⟨inserted, current⟩, installSupport, returned⟩ := supported
        simp only [StateT.run_pure, mem_support_pure_iff] at returned
        cases inserted with
        | false =>
            simp only [peer.PublicationFinish.finish, Bool.false_eq_true, ite_false] at returned
            cases returned
        | true =>
            have valueSame : value = ⟨pending.next, pending.binding.assigned_key_id, pending.encoded⟩ := by
              simpa only [peer.PublicationFinish.finish, ite_true, RustM.ok.injEq,
                core.result.Result.Ok.injEq] using congrArg Prod.fst returned
            have afterSame : after = current := congrArg Prod.snd returned
            refine ⟨PqxdhRecordLiftInterface.PeerBinding.ofSession pending.binding, ?_⟩
            rw [valueSame, afterSame, ← insertion_payload_kernel control published pending began]
            exact installSupport

/-- Successful original completion ends with an actual supported final install of the SAME opaque pending kernel at its returned key ID and exact final state. -/
theorem completion_install_supported {J S K Encoded : Type} {spec : OracleSpec J}
    (sealing : record_effects.AeadSealRequest → StateT S (OracleComp spec) (RustM AdapterSealNative.Output))
    (hash : commitment.CommitmentTranscript → StateT S (OracleComp spec) RegistrationNativePlatformCommitment.HashReply)
    (writer : record_effects.RecordWriteRequest → StateT S (OracleComp spec) (RustM (core.option.Option (Slice U8))))
    (sign : QueryImpl RegistrationSigningShared.Spec (StateT S (OracleComp spec)))
    (encode : registration.SignedResponseView → StateT S (OracleComp spec) (RustM (core.option.Option Encoded)))
    (install : U64 → PqxdhRecordLiftInterface.PeerBinding → K → StateT S (OracleComp spec) Bool)
    (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending K)
    (value : peer.PublishedPeer Encoded) (before after : S)
    (supported : (.ok (.Ok value), after) ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
        sealing hash writer sign encode install control pending).run before)) :
    ∃ binding entered, (true, after) ∈ support ((install value.key_id binding pending.kernel).run entered) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead,
    StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨outcome, middle⟩, publicationSupport, continued⟩ := supported
  cases outcome with
  | fail error | div =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after,
        StateT.run_pure, mem_support_pure_iff] at continued
      cases continued
  | ok outcome => cases outcome with
    | Err previous =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after,
          StateT.run_pure, mem_support_pure_iff] at continued
        cases continued
    | Ok published =>
        obtain ⟨binding, installed⟩ := insertion_program_supported install control published value middle after continued
        have kept := published_from_aead_kernel sealing hash writer sign encode pending published before middle publicationSupport
        rw [kept] at installed
        exact ⟨binding, middle, installed⟩

/-- Every actual successful H completion stores its SAME pending opaque kernel, with the actual last install poststate and binding; earlier callback effects remain arbitrary and retained. -/
theorem completion_kernel_success {Encoded : Type}
    (cells : QueryImpl CellSpec ProbComp)
    (sealing : record_effects.AeadSealRequest → HM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM AdapterSealNative.Output))
    (hash : commitment.CommitmentTranscript → HM (n := n) (source := source) (P := P) (KemSK := KemSK) RegistrationNativePlatformCommitment.HashReply)
    (writer : record_effects.RecordWriteRequest → HM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (core.option.Option (Slice U8))))
    (sign : QueryImpl RegistrationSigningShared.Spec (HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (encode : registration.SignedResponseView → HM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (core.option.Option Encoded)))
    (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)
    (value : peer.PublishedPeer Encoded) (before after : StateH n source P KemSK)
    (supported : (.ok (.Ok value), after) ∈ support (simulateQ cells
      ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
        sealing hash writer sign encode installKernelH control pending).run before))) :
    ∃ (binding : PqxdhRecordLiftInterface.PeerBinding), ∃ server, serverStoreH after = some server ∧
      server.records.server.peers value.key_id = some
        ⟨binding.identity, pending.kernel, binding.associatedArray server.records.server.identity⟩ := by
  have raw := PqxdhDeploymentEnvironment.support_simulateQ_subset cells _ supported
  obtain ⟨binding, entered, installed⟩ := completion_install_supported sealing hash writer sign encode
    installKernelH control pending value before after raw
  have interpreted : (true, after) ∈ support (simulateQ cells
      ((installKernelH value.key_id binding pending.kernel).run entered)) := by
    simpa only [installKernelH, worldWorkH, nativeWorkH, StateT.run, map_pure, simulateQ_pure,
      mem_support_pure_iff] using installed
  obtain ⟨server, stored, peer⟩ := install_kernel_success cells value.key_id binding pending.kernel entered (true, after)
    interpreted rfl
  exact ⟨binding, server, stored, peer⟩

/-- An actual successful selected-root Build service stores the original post-first-send opaque Server kernel at the SAME returned peer and final state. -/
theorem control_build_service_kernel {I E Reader Response : Type} {base : OracleSpec I}
    [AdapterSealPrimitive.Operations]
    (cfg : Runtime n source P KemSK E base) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (value : peer.PublishedPeer (alloc.vec.Vec U8))
    (before after : StateH n source P KemSK) (rooted : before.1.1.roots reference = .root)
    (supported : (.ok (.Ok value), after) ∈ support (simulateQ
      (CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins)
      ((buildServiceH cfg.setup codec cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer
        control reference initial).run before))) :
    ∃ server peer, serverStoreH after = some server ∧ server.records.server.peers value.key_id = some peer ∧
      peer.kernel.control.send_sequence = 1#u64 ∧ peer.kernel.control.receive_sequence = 0#u64 ∧
      peer.kernel.send_chain = (.serverToBeacon, .lineage 1) ∧
      peer.kernel.receive_chain = (.beaconToServer, .lineage 0) := by
  let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
  obtain ⟨pending, scheduled, _state, sendSequence, receiveSequence, sending, receiving,
    _material, _plaintext, _encoding, _sequence, _header⟩ :=
    control_server_schedule_run cfg.setup.source direction stop (reference, initial) before rooted
  simp only [buildServiceH, RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.program,
    StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, called, finished⟩ := supported
  rw [scheduled] at called
  have same := OracleComp.eq_of_mem_support_pure _ called
  cases same
  obtain ⟨binding, server, stored, installed⟩ := completion_kernel_success cells
    (sealingH cfg.setup codec cfg.view cfg.failure cfg.allocation) (recordHashH cfg.setup codec cfg.erased)
    (writeRecordH cfg.helper) (signingH cfg.credential) (encodeResponseH cfg.writer)
    control pending value (buildScheduleAfter before) after finished
  exact ⟨server, ⟨binding.identity, pending.kernel, binding.associatedArray server.records.server.identity⟩,
    stored, installed, sendSequence, receiveSequence, sending, receiving⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.install_kernel_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.install_kernel_success

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.completion_install_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.completion_install_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.completion_kernel_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.completion_kernel_success

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_build_service_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_build_service_kernel
