-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceOwnerAccept

/-! The actual first-record Build path retains native owner/provider coordinates and all lower effects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A E K : Type}

/-- Actual persistent marker/KDF charging changes its real record coordinates only. -/
theorem record_kind_owner_provider_frame (kind : RegistrationWorldAgreement.RecordCall) (charge : Bool)
    (before : State n source P KemSK) (result : Unit × State n source P KemSK)
    (supported : result ∈ support ((recordKind kind charge).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  simp only [recordKind, StateT.run, support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact ⟨rfl, rfl⟩

/-- Actual selected/known seal accounting keeps the same reached owners/provider on both None and Some. -/
theorem initial_account_owner_provider_frame (material : RawCtxSelectedMessageKey.Slot) (context : CtxRecordContext)
    (work : OracleComp Known.Spec (Option CtxRomRecord)) (seen : Bool)
    (before : State n source P KemSK) (result : (Option CtxRomRecord × Bool) × State n source P KemSK)
    (supported : result ∈ support (((Initial.accountSeal material context work).run seen).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  simp only [Initial.accountSeal, StateT.run_bind, StateT.run_lift, StateT.run_set,
    StateT.run_pure, pure_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, queried, continued⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at queried
  obtain ⟨lifted, queried, rfl⟩ := queried
  obtain ⟨reply, _, rfl⟩ := queried
  cases reply with
  | none =>
    subst result
    exact ⟨rfl, rfl⟩
  | some record =>
    simp only [worldWork, StateT.run] at continued
    subst result
    exact ⟨rfl, rfl⟩

private theorem initialLiftFrame (work : OracleComp ServiceSpec A) (seen : Bool)
    (before : State n source P KemSK) (result : (A × Bool) × State n source P KemSK)
    (supported : result ∈ support (((StateT.lift (StateT.lift work : ServiceM n source P KemSK A) :
      Initial.QueryM (n := n) (source := source) (P := P) (KemSK := KemSK) A).run seen).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨actual, ⟨reply, _, rfl⟩, rfl⟩ := supported
  exact ⟨rfl, rfl⟩

/-- The exact closed initial dispatcher forwards both seal constructors and every other real query without touching private owners/provider. -/
theorem initial_query_owner_provider_frame (material : RawCtxSelectedMessageKey.Slot) (context : CtxRecordContext)
    (query : Known.Spec.Domain) (seen : Bool) (before : State n source P KemSK)
    (result : (Known.Spec.Range query × Bool) × State n source P KemSK)
    (supported : result ∈ support (((Initial.queries material context query).run seen).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  rcases query with query | ⟨key, decode, query⟩
  · rcases query with ((coin | (hash | input)) | raw)
    · exact initialLiftFrame _ seen before result supported
    · exact initialLiftFrame _ seen before result supported
    · exact initial_account_owner_provider_frame material context _ seen before result supported
    · exact initialLiftFrame _ seen before result supported
  · rcases query with ((coin | (hash | input)) | raw)
    · exact initialLiftFrame _ seen before result supported
    · exact initialLiftFrame _ seen before result supported
    · exact initial_account_owner_provider_frame material context _ seen before result supported
    · exact initialLiftFrame _ seen before result supported

/-- First-record final bookkeeping commits actual platform/marker effects and retains both private native coordinates. -/
theorem initial_finish_owner_provider_frame
    (result : (Initial.Result K × (P × Bool)) × Bool) (before : State n source P KemSK) :
    (Initial.finishClient result before).2.1.1.beacons = before.1.1.beacons ∧
      (Initial.finishClient result before).2.1.2.1 = before.1.2.1 := by
  unfold Initial.finishClient
  split <;> split <;> exact ⟨rfl, rfl⟩

/-- The actual first-record client retains its same reached native owners/provider while all lower callbacks and bookkeeping execute. -/
theorem initial_client_owner_provider_frame (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (before : State n source P KemSK) (result : Initial.Result K × State n source P KemSK)
    (supported : result ∈ support ((Initial.wordClient decode allocation writer value).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  simp only [Initial.wordClient, StateT.run, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨actual, queried, rfl⟩ := supported
  have frame := record_framed_owner_provider_program _
    (initial_query_owner_provider_frame value.material
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value))
    _ false before actual queried
  have finished := initial_finish_owner_provider_frame actual.1 actual.2
  exact ⟨finished.1.trans frame.1, finished.2.trans frame.2⟩

/-- Actual publication signing preserves owners/provider while retaining sampled signing and its permanent receipt. -/
theorem signing_owner_provider_frame (credential : RegistrationNativeMldsa.Credential source)
    (query : RegistrationSigningShared.Spec.Domain) (before : State n source P KemSK)
    (result : RegistrationSigningShared.Spec.Range query × State n source P KemSK)
    (supported : result ∈ support ((signing credential query).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  cases query with
  | hash request => exact record_world_owner_provider_frame _ before result supported
  | sign request payload digest =>
    simp only [signing, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, queried, continued⟩ := supported
    simp only [signingReceipt, StateT.run, support_pure, Set.mem_singleton_iff] at continued
    obtain ⟨_, rfl, continued⟩ := continued
    change result ∈ support (pure (actual.1, signingState
      ⟨⟨request.public_key, payload, RegistrationSigningTrace.replyBytes actual.1⟩, digest⟩ actual.2)) at continued
    simp only [support_pure, Set.mem_singleton_iff] at continued
    subst result
    exact record_world_owner_provider_frame _ before actual queried

/-- Actual extracted response encoding retains every returned platform/Rust effect and the same native owners/provider. -/
theorem response_encoder_owner_provider_frame
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (view : registration.SignedResponseView) (before : State n source P KemSK)
    (result : RustM (core.option.Option (alloc.vec.Vec U8)) × State n source P KemSK)
    (supported : result ∈ support ((encodeResponse writer view).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  unfold encodeResponse RegistrationNativePlatformSourceCompletion.encodeWith at supported
  exact record_service_owner_provider_program _
    (fun query entering returned queried => record_platform_owner_provider_frame (writer query) entering returned queried)
    _ before result supported

/-- Literal publication reifies only the original signing/encoding callbacks and retains their same full returned state. -/
theorem publication_owner_provider_frame (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K)
    (before : State n source P KemSK)
    (result : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K (alloc.vec.Vec U8))
      pqxdh.ServerState) × State n source P KemSK)
    (supported : result ∈ support ((Publication.publish credential writer pending).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  rw [← Publication.publish_fold] at supported
  apply record_service_owner_provider_program _ _ _ before result supported
  intro query entering returned queried
  cases query with
  | inl query => exact signing_owner_provider_frame credential query entering returned queried
  | inr view => exact response_encoder_owner_provider_frame writer view entering returned queried

private theorem pureWordFrame (value : A) (before : State n source P KemSK)
    (result : A × State n source P KemSK) (supported : result ∈ support (pure (value, before) : OracleComp ServiceSpec _)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  simp only [support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact ⟨rfl, rfl⟩

/-- Actual all-outcome installation keeps lower insertions/refusals and the same native owners/provider. -/
theorem installation_after_owner_provider_frame {Encoded : Type} (control : pqxdh.ServerState)
    (outcome : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published Kernel Encoded) pqxdh.ServerState))
    (before : State n source P KemSK)
    (result : RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState) × State n source P KemSK)
    (supported : result ∈ support ((Installation.after control outcome).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  unfold Installation.after RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after at supported
  split at supported <;> try exact pureWordFrame _ before result supported
  simp only [RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program] at supported
  split at supported <;> try exact pureWordFrame _ before result supported
  simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff] at supported
  obtain ⟨actual, queried, continued⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at continued
  subst result
  exact record_world_owner_provider_frame _ before actual queried

/-- The original publication followed by its actual insertion continuation retains the same reached private native coordinates. -/
theorem publish_install_owner_provider_frame (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response Kernel)
    (before : State n source P KemSK)
    (result : RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × State n source P KemSK)
    (supported : result ∈ support ((Completion.publishInstall credential writer control pending).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  simp only [Completion.publishInstall, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨published, reached⟩, queried, continued⟩ := supported
  have first := publication_owner_provider_frame credential writer pending before (published, reached) queried
  have next := installation_after_owner_provider_frame control published reached result continued
  exact ⟨next.1.trans first.1, next.2.trans first.2⟩

/-- Actual outer refusal and every original Rust outcome retain real lower effects through the publication/install suffix. -/
theorem after_record_owner_provider_frame (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (outcome : Initial.Result Kernel)
    (before : State n source P KemSK)
    (result : Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) × State n source P KemSK)
    (supported : result ∈ support ((Completion.afterRecord credential writer control outcome).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  simp only [Completion.afterRecord] at supported
  split at supported <;> try exact pureWordFrame _ before result supported
  simp only [StateT.run_map, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact publish_install_owner_provider_frame credential writer control _ before actual actualSupported

/-- The literal first-record client and actual complete suffix preserve the same native coordinates on one sequential run. -/
theorem complete_initial_owner_provider_frame (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (before : State n source P KemSK)
    (result : Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) × State n source P KemSK)
    (supported : result ∈ support ((Completion.fromInitial decode allocation recordWriter credential writer control pending).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  simp only [Completion.fromInitial, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, queried, continued⟩ := supported
  have head := initial_client_owner_provider_frame decode allocation recordWriter pending before actual queried
  have tail := after_record_owner_provider_frame credential writer control actual.1 actual.2 result continued
  exact ⟨tail.1.trans head.1, tail.2.trans head.2⟩

/-- Actual Server birth scheduling keeps both entered markers and the real full cell computation without changing private native coordinates. -/
theorem server_schedule_owner_provider_frame (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (query : InitialSpec.Domain) (before : State n source P KemSK)
    (result : InitialSpec.Range query × State n source P KemSK)
    (supported : result ∈ support ((serverSchedule crypto query).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  simp only [serverSchedule, StateT.run_bind, StateT.run_lift, mem_support_bind_iff] at supported
  simp only [recordKind, referenceHandle, StateT.run, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨_, rfl, _, rfl, _, rfl, _, ⟨born, _, rfl⟩, continued⟩ := supported
  cases born
  all_goals subst result; exact ⟨rfl, rfl⟩

/-- One actual schedule and its complete first-record continuation supply the full Build service frame internally. -/
theorem build_service_owner_provider_frame (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : State n source P KemSK)
    (result : Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) × State n source P KemSK)
    (supported : result ∈ support ((Build.service crypto decode allocation recordWriter credential writer control reference initial).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  simp only [Build.service, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, queried, continued⟩ := supported
  have head := server_schedule_owner_provider_frame crypto (reference, initial) before actual queried
  have tail : result.2.1.1.beacons = actual.2.1.1.beacons ∧ result.2.1.2.1 = actual.2.1.2.1 := by
    cases outcome : actual.1 with
    | fail error =>
      simp only [outcome] at continued
      exact pureWordFrame _ actual.2 result continued
    | div =>
      simp only [outcome] at continued
      exact pureWordFrame _ actual.2 result continued
    | ok value =>
      cases value with
      | Err previous =>
        simp only [outcome] at continued
        exact pureWordFrame _ actual.2 result continued
      | Ok pending =>
        simp only [outcome] at continued
        exact complete_initial_owner_provider_frame decode allocation recordWriter credential writer control pending actual.2 result continued
  exact ⟨tail.1.trans head.1, tail.2.trans head.2⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_kind_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_kind_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_account_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_account_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_query_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_query_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_finish_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_finish_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_client_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_client_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.signing_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.signing_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.response_encoder_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.response_encoder_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publication_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publication_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.installation_after_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.installation_after_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publish_install_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publish_install_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.after_record_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.after_record_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.complete_initial_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.complete_initial_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_schedule_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_schedule_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_service_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_service_owner_provider_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_query_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_account_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_client_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_query_owner_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_finish_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.signing_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_world_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.response_encoder_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_service_owner_provider_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_platform_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publication_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.signing_owner_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.response_encoder_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.installation_after_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_world_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publish_install_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publication_owner_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.installation_after_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.after_record_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publish_install_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.complete_initial_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_client_owner_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.after_record_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_service_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_schedule_owner_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.complete_initial_owner_provider_frame]
