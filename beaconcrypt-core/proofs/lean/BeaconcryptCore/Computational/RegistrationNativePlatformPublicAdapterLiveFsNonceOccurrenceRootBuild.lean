-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceRootAccept

/-! The actual first-record Build service preserves its internal native root-table and memo invariant through every initial seal, publication, encoding, installation and failure branch. All callbacks are the original executed callbacks at the same reached state. -/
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

/-- Actual adaptive interpretation retains both local and backend state while composing internally supplied root preservation. -/
theorem framed_root_state_program {ι S : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (StateT S (ServiceM n source P KemSK))) (index : Nat)
    (step : ∀ query localBefore before, RootStateInvariant index before → ∀ result,
      result ∈ support (((implementation query).run localBefore).run before) → RootStateInvariant index result.2)
    (work : OracleComp spec A) (localBefore : S) (before : State n source P KemSK)
    (held : RootStateInvariant index before) (result : (A × S) × State n source P KemSK)
    (supported : result ∈ support (((simulateQ implementation work).run localBefore).run before)) :
    RootStateInvariant index result.2 := by
  induction work using OracleComp.inductionOn generalizing localBefore before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨⟨reply, reachedLocal⟩, reached⟩, queried, continued⟩ := supported
    exact ih reply reachedLocal reached (step query localBefore before held _ queried) result continued

/-- Actual selected/known seal accounting keeps the same reached root fields on both None and Some. -/
theorem initial_account_root_state_invariant (index : Nat) (material : RawCtxSelectedMessageKey.Slot) (context : CtxRecordContext)
    (work : OracleComp Known.Spec (Option CtxRomRecord)) (seen : Bool)
    (before : State n source P KemSK) (held : RootStateInvariant index before) (result : (Option CtxRomRecord × Bool) × State n source P KemSK)
    (supported : result ∈ support (((Initial.accountSeal material context work).run seen).run before)) :
    RootStateInvariant index result.2 := by
  simp only [Initial.accountSeal, StateT.run_bind, StateT.run_lift, StateT.run_set,
    StateT.run_pure, pure_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, queried, continued⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at queried
  obtain ⟨lifted, queried, rfl⟩ := queried
  obtain ⟨reply, _, rfl⟩ := queried
  cases reply with
  | none =>
    subst result
    exact held
  | some record =>
    simp only [worldWork, StateT.run] at continued
    subst result
    exact held

private theorem initialLiftRoot (index : Nat) (work : OracleComp ServiceSpec A) (seen : Bool)
    (before : State n source P KemSK) (held : RootStateInvariant index before) (result : (A × Bool) × State n source P KemSK)
    (supported : result ∈ support (((StateT.lift (StateT.lift work : ServiceM n source P KemSK A) :
      Initial.QueryM (n := n) (source := source) (P := P) (KemSK := KemSK) A).run seen).run before)) :
    RootStateInvariant index result.2 := by
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨actual, ⟨reply, _, rfl⟩, rfl⟩ := supported
  exact held

/-- The exact closed initial dispatcher forwards both seal constructors and every other real query without touching private root fields. -/
theorem initial_query_root_state_invariant (index : Nat) (material : RawCtxSelectedMessageKey.Slot) (context : CtxRecordContext)
    (query : Known.Spec.Domain) (seen : Bool) (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : (Known.Spec.Range query × Bool) × State n source P KemSK)
    (supported : result ∈ support (((Initial.queries material context query).run seen).run before)) :
    RootStateInvariant index result.2 := by
  rcases query with query | ⟨key, decode, query⟩
  · rcases query with ((coin | (hash | input)) | raw)
    · exact initialLiftRoot index _ seen before held result supported
    · exact initialLiftRoot index _ seen before held result supported
    · exact initial_account_root_state_invariant index material context _ seen before held result supported
    · exact initialLiftRoot index _ seen before held result supported
  · rcases query with ((coin | (hash | input)) | raw)
    · exact initialLiftRoot index _ seen before held result supported
    · exact initialLiftRoot index _ seen before held result supported
    · exact initial_account_root_state_invariant index material context _ seen before held result supported
    · exact initialLiftRoot index _ seen before held result supported

/-- First-record final bookkeeping commits actual platform/marker effects and retains both root fields. -/
theorem initial_finish_root_state_invariant (index : Nat)
    (result : (Initial.Result K × (P × Bool)) × Bool) (before : State n source P KemSK) (held : RootStateInvariant index before) :
    RootStateInvariant index (Initial.finishClient result before).2 := by
  unfold Initial.finishClient
  split <;> split <;> exact root_state_transport index before _ held rfl rfl

/-- The actual first-record client retains its same reached native root fields while all lower callbacks and bookkeeping execute. -/
theorem initial_client_root_state_invariant (index : Nat) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (before : State n source P KemSK) (held : RootStateInvariant index before) (result : Initial.Result K × State n source P KemSK)
    (supported : result ∈ support ((Initial.wordClient decode allocation writer value).run before)) :
    RootStateInvariant index result.2 := by
  simp only [Initial.wordClient, StateT.run, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨actual, queried, rfl⟩ := supported
  have frame := framed_root_state_program _ index
    (initial_query_root_state_invariant index value.material
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value))
    _ false before held actual queried
  have finished := initial_finish_root_state_invariant index actual.1 actual.2 frame
  exact finished

/-- Actual publication signing preserves root fields while retaining sampled signing and its permanent receipt. -/
theorem signing_root_state_invariant (index : Nat) (credential : RegistrationNativeMldsa.Credential source)
    (query : RegistrationSigningShared.Spec.Domain) (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : RegistrationSigningShared.Spec.Range query × State n source P KemSK)
    (supported : result ∈ support ((signing credential query).run before)) :
    RootStateInvariant index result.2 := by
  cases query with
  | hash request => exact world_root_state_invariant index _ before held result supported
  | sign request payload digest =>
    simp only [signing, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, queried, continued⟩ := supported
    simp only [signingReceipt, StateT.run, support_pure, Set.mem_singleton_iff] at continued
    obtain ⟨_, rfl, continued⟩ := continued
    change result ∈ support (pure (actual.1, signingState
      ⟨⟨request.public_key, payload, RegistrationSigningTrace.replyBytes actual.1⟩, digest⟩ actual.2)) at continued
    simp only [support_pure, Set.mem_singleton_iff] at continued
    subst result
    exact world_root_state_invariant index _ before held actual queried

/-- Actual extracted response encoding retains every returned platform/Rust effect and the same native root fields. -/
theorem response_encoder_root_state_invariant (index : Nat)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (view : registration.SignedResponseView) (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : RustM (core.option.Option (alloc.vec.Vec U8)) × State n source P KemSK)
    (supported : result ∈ support ((encodeResponse writer view).run before)) :
    RootStateInvariant index result.2 := by
  unfold encodeResponse RegistrationNativePlatformSourceCompletion.encodeWith at supported
  exact service_root_state_invariant _ index
    (fun query entering prior returned queried => platform_root_state_invariant index (writer query) entering prior returned queried)
    _ before held result supported

/-- Literal publication reifies only the original signing/encoding callbacks and retains their same full returned state. -/
theorem publication_root_state_invariant (index : Nat) (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K)
    (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K (alloc.vec.Vec U8))
      pqxdh.ServerState) × State n source P KemSK)
    (supported : result ∈ support ((Publication.publish credential writer pending).run before)) :
    RootStateInvariant index result.2 := by
  rw [← Publication.publish_fold] at supported
  apply service_root_state_invariant _ index _ _ before held result supported
  intro query entering prior returned queried
  cases query with
  | inl query => exact signing_root_state_invariant index credential query entering prior returned queried
  | inr view => exact response_encoder_root_state_invariant index writer view entering prior returned queried

private theorem pureRoot (index : Nat) (value : A) (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : A × State n source P KemSK) (supported : result ∈ support (pure (value, before) : OracleComp ServiceSpec _)) :
    RootStateInvariant index result.2 := by
  simp only [support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact held

/-- Actual all-outcome installation keeps lower insertions/refusals and the same native root fields. -/
theorem installation_after_root_state_invariant (index : Nat) {Encoded : Type} (control : pqxdh.ServerState)
    (outcome : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published Kernel Encoded) pqxdh.ServerState))
    (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState) × State n source P KemSK)
    (supported : result ∈ support ((Installation.after control outcome).run before)) :
    RootStateInvariant index result.2 := by
  unfold Installation.after RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after at supported
  split at supported <;> try exact pureRoot index _ before held result supported
  simp only [RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program] at supported
  split at supported <;> try exact pureRoot index _ before held result supported
  simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff] at supported
  obtain ⟨actual, queried, continued⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at continued
  subst result
  exact world_root_state_invariant index _ before held actual queried

/-- The original publication followed by its actual insertion continuation retains the same reached root fields. -/
theorem publish_install_root_state_invariant (index : Nat) (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response Kernel)
    (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × State n source P KemSK)
    (supported : result ∈ support ((Completion.publishInstall credential writer control pending).run before)) :
    RootStateInvariant index result.2 := by
  simp only [Completion.publishInstall, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨published, reached⟩, queried, continued⟩ := supported
  have first := publication_root_state_invariant index credential writer pending before held (published, reached) queried
  have next := installation_after_root_state_invariant index control published reached first result continued
  exact next

/-- Actual outer refusal and every original Rust outcome retain real lower effects through the publication/install suffix. -/
theorem after_record_root_state_invariant (index : Nat) (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (outcome : Initial.Result Kernel)
    (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) × State n source P KemSK)
    (supported : result ∈ support ((Completion.afterRecord credential writer control outcome).run before)) :
    RootStateInvariant index result.2 := by
  simp only [Completion.afterRecord] at supported
  split at supported <;> try exact pureRoot index _ before held result supported
  simp only [StateT.run_map, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact publish_install_root_state_invariant index credential writer control _ before held actual actualSupported

/-- The literal first-record client and actual complete suffix preserve the same root fields on one sequential run. -/
theorem complete_initial_root_state_invariant (index : Nat) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) × State n source P KemSK)
    (supported : result ∈ support ((Completion.fromInitial decode allocation recordWriter credential writer control pending).run before)) :
    RootStateInvariant index result.2 := by
  simp only [Completion.fromInitial, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, queried, continued⟩ := supported
  have head := initial_client_root_state_invariant index decode allocation recordWriter pending before held actual queried
  have tail := after_record_root_state_invariant index credential writer control actual.1 actual.2 head result continued
  exact tail

/-- Actual Server birth scheduling keeps both entered markers and the real full cell computation without changing root fields. -/
theorem server_schedule_root_state_invariant (index : Nat) (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (query : InitialSpec.Domain) (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : InitialSpec.Range query × State n source P KemSK)
    (supported : result ∈ support ((serverSchedule crypto query).run before)) :
    RootStateInvariant index result.2 := by
  simp only [serverSchedule, StateT.run_bind, StateT.run_lift, mem_support_bind_iff] at supported
  simp only [recordKind, referenceHandle, StateT.run, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨_, rfl, _, rfl, _, rfl, _, ⟨born, _, rfl⟩, continued⟩ := supported
  cases born
  all_goals subst result; exact root_state_transport index before _ held rfl rfl

/-- One actual schedule and its complete first-record continuation supply the full Build service frame internally. -/
theorem build_service_root_state_invariant (index : Nat) (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) × State n source P KemSK)
    (supported : result ∈ support ((Build.service crypto decode allocation recordWriter credential writer control reference initial).run before)) :
    RootStateInvariant index result.2 := by
  simp only [Build.service, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, queried, continued⟩ := supported
  have head := server_schedule_root_state_invariant index crypto (reference, initial) before held actual queried
  have tail : RootStateInvariant index result.2 := by
    cases outcome : actual.1 with
    | fail error =>
      simp only [outcome] at continued
      exact pureRoot index _ actual.2 head result continued
    | div =>
      simp only [outcome] at continued
      exact pureRoot index _ actual.2 head result continued
    | ok value =>
      cases value with
      | Err previous =>
        simp only [outcome] at continued
        exact pureRoot index _ actual.2 head result continued
      | Ok pending =>
        simp only [outcome] at continued
        exact complete_initial_root_state_invariant index decode allocation recordWriter credential writer control pending actual.2 head result continued
  exact tail

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.framed_root_state_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.framed_root_state_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_account_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_account_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_query_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_query_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_finish_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_finish_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_client_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_client_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.signing_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.signing_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.response_encoder_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.response_encoder_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publication_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publication_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.installation_after_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.installation_after_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publish_install_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publish_install_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.after_record_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.after_record_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.complete_initial_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.complete_initial_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_schedule_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_schedule_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_service_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_service_root_state_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.framed_root_state_program includes [OracleComp.inductionOn]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_account_root_state_invariant includes [mem_support_bind_iff]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_query_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_account_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_client_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.framed_root_state_program, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_finish_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.signing_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.response_encoder_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_root_state_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publication_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.signing_root_state_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.response_encoder_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.installation_after_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publish_install_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publication_root_state_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.installation_after_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.after_record_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publish_install_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.complete_initial_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_client_root_state_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.after_record_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_service_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_schedule_root_state_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.complete_initial_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_finish_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_state_transport]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_schedule_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_state_transport]
