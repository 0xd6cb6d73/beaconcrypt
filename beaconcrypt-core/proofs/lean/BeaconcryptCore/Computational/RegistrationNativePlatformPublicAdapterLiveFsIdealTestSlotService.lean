-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial

/-! The complete original Server service derives its installed root-aligned kernel from the actual schedule. Publication keys are matched to the actual guarded install argument, and every original refusal or Rust outcome retains all previously installed kernels. These are local controller facts, not final caller certificates. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation (RootKernel ExistingKernels)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld (Stable stable_existing existing_trans)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects (SameKernels)
open RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate (Response)
open RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate (Published)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Encoded : Type}

/-- A successful public reply identifies its actual installed selected-root kernel at that same returned key. -/
def ReplyAt (handle : CellService.Handle)
    (reply : RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState))
    (native : Native n source P) : Prop :=
  ∀ published, reply = ok (.Ok published) → ∃ current,
    kernel (.serverPeer published.key_id) native = some current ∧ RootKernel handle .serverToBeacon current

private theorem reflexive (before : Native n source P) : ExistingKernels before before := by
  intro owner current present
  exact ⟨current, present, fun _ aligned => aligned⟩

private theorem install_roots (keyId : U64) (binding : PeerBinding) (current : Kernel)
    (before : State n source P KemSK) (result : Bool × State n source P KemSK)
    (reached : result ∈ support ((installKernelWord keyId binding current).run before)) :
    result.2.1.1.roots = before.1.1.roots := by
  change result ∈ support (pure ((installServerKernel keyId binding current before.1.1.server.world.world).1,
    replaceRecord (installServerKernel keyId binding current before.1.1.server.world.world).2 before)) at reached
  simp only [support_pure, Set.mem_singleton_iff] at reached
  subst result
  rfl

/-- The actual insertion reply uses exactly its install argument key and the same publication kernel, retaining all failure branches and old kernels. -/
theorem install_fields (control : pqxdh.ServerState) (publication : Published Kernel Encoded)
    (handle : CellService.Handle) (aligned : RootKernel handle .serverToBeacon publication.kernel)
    (before : State n source P KemSK)
    (result : RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState) × State n source P KemSK)
    (reached : result ∈ support ((Installation.install control publication).run before)) :
    result.2.1.1.roots = before.1.1.roots ∧ ExistingKernels result.2.1.1 before.1.1 ∧ ReplyAt handle result.1 result.2.1.1 := by
  unfold Installation.install RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program at reached
  cases begun : RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin control publication with
  | fail error =>
      simp only [begun, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨rfl, reflexive _, by intro published successful; cases successful⟩
  | div =>
      simp only [begun, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨rfl, reflexive _, by intro published successful; cases successful⟩
  | ok outcome =>
      cases outcome with
      | Err previous =>
          simp only [begun, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact ⟨rfl, reflexive _, by intro published successful; cases successful⟩
      | Ok pending =>
          simp only [begun, StateT.run_bind, mem_support_bind_iff] at reached
          obtain ⟨inserted, called, returned⟩ := reached
          have retained := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.server_word_existing
            _ _ pending.kernel before inserted called
          have roots := install_roots _ _ pending.kernel before inserted called
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
          subst result
          refine ⟨roots, retained, ?_⟩
          intro published successful
          cases flag : inserted.1 with
          | false => simp only [peer.PublicationFinish.finish, flag, Bool.false_eq_true, ite_false] at successful; cases successful
          | true =>
              simp only [peer.PublicationFinish.finish, flag, ite_true] at successful
              cases core.result.Result.Ok.inj (RustM.ok.inj successful)
              refine ⟨pending.kernel,
                RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.server_word_inserted
                  _ _ pending.kernel before inserted called flag, ?_⟩
              rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInstallation.begin_kernel control publication pending begun]
              exact aligned

private theorem after_install (control : pqxdh.ServerState)
    (outcome : RustM (core.result.Result (Published Kernel Encoded) pqxdh.ServerState))
    (handle : CellService.Handle)
    (aligned : ∀ publication, outcome = ok (.Ok publication) → RootKernel handle .serverToBeacon publication.kernel)
    (before : State n source P KemSK)
    (result : RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState) × State n source P KemSK)
    (reached : result ∈ support ((Installation.after control outcome).run before)) :
    result.2.1.1.roots = before.1.1.roots ∧ ExistingKernels result.2.1.1 before.1.1 ∧ ReplyAt handle result.1 result.2.1.1 := by
  cases outcome with
  | fail error =>
      simp only [Installation.after, RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨rfl, reflexive _, by intro published successful; cases successful⟩
  | div =>
      simp only [Installation.after, RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨rfl, reflexive _, by intro published successful; cases successful⟩
  | ok outcome =>
      cases outcome with
      | Err previous =>
          simp only [Installation.after, RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after,
            StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact ⟨rfl, reflexive _, by intro published successful; cases successful⟩
      | Ok publication => exact install_fields control publication handle (aligned publication rfl) before result reached

/-- Actual publication and insertion derive the successful assigned-key/kernel association from the same supported publication result. -/
theorem publish_install_fields (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (response : Response Kernel) (handle : CellService.Handle)
    (aligned : RootKernel handle .serverToBeacon response.kernel)
    (before : State n source P KemSK)
    (result : RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × State n source P KemSK)
    (reached : result ∈ support ((Completion.publishInstall credential writer control response).run before)) :
    result.2.1.1.roots = before.1.1.roots ∧ ExistingKernels result.2.1.1 before.1.1 ∧ ReplyAt handle result.1 result.2.1.1 := by
  simp only [Completion.publishInstall, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨publication, called, continued⟩ := reached
  have fields := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.publish_root
    credential writer response handle .serverToBeacon aligned before publication called
  have afterFields := after_install control publication.1 handle fields.2 publication.2 result continued
  refine ⟨afterFields.1.trans fields.1.1, ?_, afterFields.2.2⟩
  exact existing_trans _ _ _ afterFields.2.1
    (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.existing_same _ _ fields.1)

private theorem after_record (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (outcome : Initial.Result Kernel) (handle : CellService.Handle)
    (aligned : ∀ response, outcome = some (ok (.Ok response)) → RootKernel handle .serverToBeacon response.kernel)
    (before : State n source P KemSK)
    (result : Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) × State n source P KemSK)
    (reached : result ∈ support ((Completion.afterRecord credential writer control outcome).run before)) :
    result.2.1.1.roots = before.1.1.roots ∧ ExistingKernels result.2.1.1 before.1.1 ∧
      ∀ published, result.1 = some (ok (.Ok published)) → ∃ current,
        kernel (.serverPeer published.key_id) result.2.1.1 = some current ∧ RootKernel handle .serverToBeacon current := by
  cases outcome with
  | none =>
      simp only [Completion.afterRecord, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨rfl, reflexive _, by intro published successful; cases successful⟩
  | some outcome =>
      cases outcome with
      | fail error =>
          simp only [Completion.afterRecord, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact ⟨rfl, reflexive _, by intro published successful; cases successful⟩
      | div =>
          simp only [Completion.afterRecord, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact ⟨rfl, reflexive _, by intro published successful; cases successful⟩
      | ok outcome =>
          cases outcome with
          | Err previous =>
              simp only [Completion.afterRecord, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
              subst result
              exact ⟨rfl, reflexive _, by intro published successful; cases successful⟩
          | Ok response =>
              simp only [Completion.afterRecord, StateT.run_map, support_map] at reached
              obtain ⟨actual, called, rfl⟩ := reached
              have fields := publish_install_fields credential writer control response handle (aligned response rfl) before actual called
              exact ⟨fields.1, fields.2.1, fun published successful => fields.2.2 published (Option.some.inj successful)⟩

/-- The whole original completion keeps old live kernels and installs the same root-aligned kernel at its actual returned public key. -/
theorem from_initial_fields (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (handle : CellService.Handle) (aligned : RootKernel handle .serverToBeacon value.kernel)
    (before : State n source P KemSK)
    (result : Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) × State n source P KemSK)
    (reached : result ∈ support ((Completion.fromInitial decode allocation recordWriter credential writer control value).run before)) :
    result.2.1.1.roots = before.1.1.roots ∧ ExistingKernels result.2.1.1 before.1.1 ∧
      ∀ published, result.1 = some (ok (.Ok published)) → ∃ current,
        kernel (.serverPeer published.key_id) result.2.1.1 = some current ∧ RootKernel handle .serverToBeacon current := by
  simp only [Completion.fromInitial, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨record, called, continued⟩ := reached
  have fields := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.word_root
    decode allocation recordWriter value handle .serverToBeacon aligned before record called
  have afterFields := after_record credential writer control record.1 handle fields.2 record.2 result continued
  exact ⟨afterFields.1.trans fields.1.1,
    existing_trans _ _ _ afterFields.2.1 (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.existing_same _ _ fields.1),
    afterFields.2.2⟩

/-- The actual full schedule supplies the root-alignment fact internally, including every zero-seal refusal and failed completion. -/
theorem service_fields (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : State n source P KemSK)
    (result : Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) × State n source P KemSK)
    (reached : result ∈ support ((Build.service crypto decode allocation recordWriter credential writer control reference initial).run before)) :
    result.2.1.1.roots = before.1.1.roots ∧ ExistingKernels result.2.1.1 before.1.1 ∧
      ∀ published, result.1 = some (ok (.Ok published)) → ∃ current,
        kernel (.serverPeer published.key_id) result.2.1.1 = some current ∧
          RootKernel (before.1.1.roots reference) .serverToBeacon current := by
  rw [Build.service_run, mem_support_bind_iff] at reached
  obtain ⟨scheduled, called, continued⟩ := reached
  have fields := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.schedule_fields crypto (reference, initial) before scheduled called
  have suffix : result.2.1.1.roots = scheduled.2.1.1.roots ∧ ExistingKernels result.2.1.1 scheduled.2.1.1 ∧
      ∀ published, result.1 = some (ok (.Ok published)) → ∃ current,
        kernel (.serverPeer published.key_id) result.2.1.1 = some current ∧
          RootKernel (before.1.1.roots reference) .serverToBeacon current := by
    cases outcome : scheduled.1 with
    | fail error =>
        rw [outcome] at continued
        change result ∈ support (pure (some (RustM.fail error), scheduled.2)) at continued
        simp only [support_pure, Set.mem_singleton_iff] at continued
        subst result
        exact ⟨rfl, reflexive _, by intro published successful; cases successful⟩
    | div =>
        rw [outcome] at continued
        change result ∈ support (pure (some RustM.div, scheduled.2)) at continued
        simp only [support_pure, Set.mem_singleton_iff] at continued
        subst result
        exact ⟨rfl, reflexive _, by intro published successful; cases successful⟩
    | ok value =>
        cases value with
        | Err previous =>
            rw [outcome] at continued
            change result ∈ support (pure (some (RustM.ok (.Err previous)), scheduled.2)) at continued
            simp only [support_pure, Set.mem_singleton_iff] at continued
            subst result
            exact ⟨rfl, reflexive _, by intro published successful; cases successful⟩
        | Ok pending =>
            rw [outcome] at continued
            change result ∈ support ((Completion.fromInitial decode allocation recordWriter credential writer control pending).run scheduled.2) at continued
            exact from_initial_fields decode allocation recordWriter credential writer control pending
              (before.1.1.roots reference) (fields.2 pending outcome) scheduled.2 result
              continued
  exact ⟨suffix.1.trans fields.1.1,
    existing_trans _ _ _ suffix.2.1 (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.existing_same _ _ fields.1),
    suffix.2.2⟩

/-- The original frontend commit can report success only from the same successful service publication and returned key. -/
theorem commit_fields (handle : CellService.Handle)
    (reply : RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState))
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) (native : Native n source P)
    (held : ReplyAt handle reply native) (keyId : U64) (encoded : Encoded)
    (returned : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit reply front).1 = ok (some (keyId, encoded))) :
    ∃ current, kernel (.serverPeer keyId) native = some current ∧ RootKernel handle .serverToBeacon current := by
  cases reply with
  | fail error => cases returned
  | div => cases returned
  | ok outcome =>
      cases outcome with
      | Err previous => cases returned
      | Ok published =>
          cases Option.some.inj (RustM.ok.inj returned)
          exact held published rfl

open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords (Coherent)

/-- The actual service result and matching client root write preserve every live selected-root entry, deriving the new entry from the same install reply. -/
theorem service_client (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (session : Nat)
    (client : StateG CellService.Handle source KemSK) (before : State n source P KemSK)
    (held : Coherent client before.1.1)
    (result : Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) × State n source P KemSK)
    (reached : result ∈ support ((Build.service crypto decode allocation recordWriter credential writer control reference initial).run before)) :
    Coherent {client with roots := match result.1 with
      | some (.ok (.Ok published)) => Function.update client.roots (.serverPeer published.key_id)
          (some ⟨.server, before.1.1.roots reference, some session⟩)
      | _ => client.roots} result.2.1.1 := by
  have fields := service_fields crypto decode allocation recordWriter credential writer control reference initial before result reached
  have prior := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_existing
    client before.1.1 result.2.1.1 held fields.2.1
  cases outcomeEq : result.1 with
  | none => exact prior
  | some actualReply =>
      cases actualReply with
      | fail error => exact prior
      | div => exact prior
      | ok outcome =>
          cases outcome with
          | Err previous => exact prior
          | Ok published =>
              apply RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_update
                client result.2.1.1 prior (.serverPeer published.key_id)
                (some ⟨.server, before.1.1.roots reference, some session⟩)
              intro value present selected
              cases Option.some.inj present
              obtain ⟨current, located, aligned⟩ := fields.2.2 published outcomeEq
              exact ⟨current, located, aligned selected⟩

/-- The actual optional service and original frontend commit expose the same installed root kernel, with component refusal distinct from successful publication. -/
theorem service_commit_fields (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK)
    (result : Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) × State n source P KemSK)
    (reached : result ∈ support ((Build.service crypto decode allocation recordWriter credential writer control reference initial).run before))
    (keyId : U64) (encoded : alloc.vec.Vec U8)
    (returned : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit (result.1.getD .div) front).1 = ok (some (keyId, encoded))) :
    ∃ current, kernel (.serverPeer keyId) result.2.1.1 = some current ∧
      RootKernel (before.1.1.roots reference) .serverToBeacon current := by
  have fields := service_fields crypto decode allocation recordWriter credential writer control reference initial before result reached
  cases reply : result.1 with
  | none => simp only [reply, Option.getD_none] at returned; cases returned
  | some value =>
      apply commit_fields (before.1.1.roots reference) value front result.2.1.1 ?_ keyId encoded
        (by simpa only [reply, Option.getD_some] using returned)
      intro published successful
      exact fields.2.2 published (reply.trans (congrArg some successful))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.ReplyAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.ReplyAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.install_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.install_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.publish_install_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.publish_install_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.from_initial_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.from_initial_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.service_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.service_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.commit_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.commit_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.service_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.service_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.service_commit_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.service_commit_fields

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.install_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.server_word_inserted]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.publish_install_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.publish_root]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.from_initial_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.word_root]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.service_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.schedule_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.service_client includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.service_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.service_commit_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.commit_fields]
