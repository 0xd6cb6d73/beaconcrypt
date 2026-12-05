-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrencePublishInstallAllowance

/-! The complete first-record, publication and installation body spends only its input material's initial seal charge and adds at most its same input kernel's sending potential. Every actual refusal, allocation failure, writer result and reached state is retained. Birth origin and total directional one-use are still internal downstream obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate (Response)
open RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending (Pending)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K E : Type}
variable (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
variable (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

private theorem initial_completion_bind_apply {X Y S : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let actual ← work before; next actual.1 actual.2) := rfl

private theorem initial_completion_map_apply {X Y S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = (fun actual => (f actual.1, actual.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

private theorem initial_record_same_kernel
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : Pending K) (record : CtxRomAuth.CtxRomRecord) (before : State n source P KemSK)
    (result : RustM (core.result.Result (Response K) pqxdh.ServerState) × State n source P KemSK)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program
      (Initial.wordWriter writer) value record).run before))
    (response : Response K) (success : result.1 = .ok (.Ok response)) :
    response.kernel = value.kernel := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program,
    StateT.run_map, support_map] at supported
  obtain ⟨⟨outcome, reached⟩, _, rfl⟩ := supported
  cases outcome with
  | fail error => cases success
  | div => cases success
  | ok outcome => cases outcome with
    | Err previous => cases success
    | Ok actual => cases success; rfl

private theorem initial_sealing_same_kernel (decode : AdaptiveCtxReceive.RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : Pending K) (plaintext : Slice U8) (before : State n source P KemSK)
    (result : Initial.Result K × State n source P KemSK)
    (supported : result ∈ support ((Initial.wordSealing decode writer value plaintext).run before))
    (response : Response K) (success : result.1 = some (.ok (.Ok response))) :
    response.kernel = value.kernel := by
  simp only [Initial.wordSealing, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨reply, reached⟩, _, continued⟩ := supported
  cases reply with
  | none =>
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
    subst result
    cases success
  | some record =>
    simp only [initial_completion_bind_apply, recordKind, StateT.run, pure_bind, initial_completion_map_apply, support_map] at continued
    obtain ⟨actual, queried, rfl⟩ := continued
    exact initial_record_same_kernel writer value record _ actual queried response (Option.some.inj success)

private theorem initial_prepare_same_kernel (decode : AdaptiveCtxReceive.RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : Pending K) (plaintext : record_effects.SealPlaintextRequest) (before : State n source P KemSK)
    (result : Initial.Result K × State n source P KemSK)
    (supported : result ∈ support ((Initial.wordPrepare decode allocation writer value plaintext).run before))
    (response : Response K) (success : result.1 = some (.ok (.Ok response))) :
    response.kernel = value.kernel := by
  cases plaintext with
  | Single bytes => exact initial_sealing_same_kernel decode writer value bytes before result supported response success
  | Prefixed header application =>
    simp only [Initial.wordPrepare, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨allocated, reached⟩, _, continued⟩ := supported
    cases allocated with
    | fail error =>
      simp only [initial_completion_bind_apply, recordKind, StateT.run, pure_bind] at continued
      subst result
      cases success
    | div =>
      simp only [initial_completion_bind_apply, recordKind, StateT.run, pure_bind] at continued
      subst result
      cases success
    | ok allocated => cases allocated with
      | none =>
        simp only [initial_completion_bind_apply, recordKind, StateT.run, pure_bind] at continued
        subst result
        cases success
      | some bytes => exact initial_sealing_same_kernel decode writer value bytes reached result continued response success

/-- The full original initial client returns its SAME input kernel on every successful record outcome. -/
theorem initial_client_success_kernel (decode : AdaptiveCtxReceive.RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : Pending K) (before : State n source P KemSK) (result : Initial.Result K × State n source P KemSK)
    (supported : result ∈ support ((Initial.wordClient decode allocation writer value).run before))
    (response : Response K) (success : result.1 = some (.ok (.Ok response))) :
    response.kernel = value.kernel := by
  rw [Initial.client_word_run] at supported
  exact initial_prepare_same_kernel decode allocation writer value _ before result supported response success

private theorem after_record_allowance (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (kernel : Kernel) (outcome : Initial.Result Kernel)
    (same : ∀ response, outcome = some (.ok (.Ok response)) → response.kernel = kernel)
    (before : State n source P KemSK)
    (result : Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) × State n source P KemSK)
    (supported : result ∈ support ((Completion.afterRecord credential writer control outcome).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world + sendPotential direction ordinal kernel.send_chain := by
  cases outcome with
  | none =>
    simp only [Completion.afterRecord, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact Nat.le_add_right _ _
  | some outcome => cases outcome with
    | fail error =>
      simp only [Completion.afterRecord, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact Nat.le_add_right _ _
    | div =>
      simp only [Completion.afterRecord, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact Nat.le_add_right _ _
    | ok outcome => cases outcome with
      | Err previous =>
        simp only [Completion.afterRecord, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact Nat.le_add_right _ _
      | Ok response =>
        simp only [Completion.afterRecord, StateT.run_map, support_map] at supported
        obtain ⟨actual, entered, rfl⟩ := supported
        have paid := publish_install_allowance direction ordinal credential writer control response before actual entered
        rw [same response rfl] at paid
        exact paid

/-- The entire actual first-record/publication/install body spends at most its original material charge. -/
theorem compiled_from_initial_selected_seal_bound (decode : AdaptiveCtxReceive.RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (value : Pending Kernel) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Completion.fromInitial decode allocation recordWriter credential writer control value).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (birthInitialCharge false value.material) := by
  unfold Completion.fromInitial
  simp only [StateT.run_bind, simulateQ_bind]
  refine isQueryBoundP_bind (n := birthInitialCharge false value.material) (m := 0)
    (compiled_initial_client_bound kdf world stop direction ordinal decode allocation recordWriter value before counter) ?_
  intro actual _supported
  exact compiled_after_record_selected_seal_zero kdf world stop direction ordinal credential writer control actual.1.1 actual.1.2 actual.2

/-- One complete actual initial body retains both intermediate stages and pays only its SAME original kernel's potential. -/
theorem from_initial_allowance (decode : AdaptiveCtxReceive.RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (value : Pending Kernel) (before : State n source P KemSK)
    (result : Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) × State n source P KemSK)
    (supported : result ∈ support ((Completion.fromInitial decode allocation recordWriter credential writer control value).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world + sendPotential direction ordinal value.kernel.send_chain := by
  simp only [Completion.fromInitial, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨outcome, reached⟩, queried, continued⟩ := supported
  have frame := initial_client_physical_frame decode allocation recordWriter value before (outcome, reached) queried
  have allowance := record_allowance_frame direction ordinal before.1.1.server.world.world reached.1.1.server.world.world
    (congrArg Prod.fst frame) (congrArg Prod.snd frame)
  have paid := after_record_allowance direction ordinal credential writer control value.kernel outcome
    (fun response success => initial_client_success_kernel decode allocation recordWriter value before (outcome, reached) queried response success)
    reached result continued
  rw [allowance] at paid
  exact paid

/-- The SAME entire compiled initial/publication/install result adds at most its supplied kernel's potential. -/
theorem compiled_from_initial_allowance (decode : AdaptiveCtxReceive.RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (value : Pending Kernel) (before : State n source P KemSK) (counter : Nat)
    (result : (Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Completion.fromInitial decode allocation recordWriter credential writer control value).run before))).run counter)) :
    recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world + sendPotential direction ordinal value.kernel.send_chain :=
  from_initial_allowance direction ordinal decode allocation recordWriter credential writer control value before result.1
    (compiled_service_forward_support kdf world stop direction ordinal _ counter result supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_client_success_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_client_success_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_from_initial_selected_seal_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_from_initial_selected_seal_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.from_initial_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.from_initial_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_from_initial_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_from_initial_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_client_success_kernel includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client_word_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_from_initial_selected_seal_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_initial_client_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_after_record_selected_seal_zero]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.from_initial_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_client_success_kernel, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_client_physical_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publish_install_allowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_from_initial_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.from_initial_allowance]
