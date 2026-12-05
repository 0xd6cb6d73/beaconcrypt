-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureJoin
/-! The literal fallible prefix preparation and complete original first-record client retain every allocator/Rust branch, entered seal marker and actual reached Word/P. The original source syntax supplies the exact seal request, with no caller bit or body certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Kernel : Type}

/-- Every actual failed preparation emits its original seal marker; only returned bytes reach the actual seal suffix. -/
noncomputable def erasedPrepareReply (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (allocated : RustM (Option (alloc.vec.Vec U8)) × SlotViewType n source P KemSK) :
    OracleComp ServiceSpec (Initial.Result Kernel × SlotViewType n source P KemSK) :=
  match allocated.1 with
  | .fail error => pure (some (.fail error), recordViewedMarker (source := source) .seal allocated.2)
  | .div => pure (some .div, recordViewedMarker (source := source) .seal allocated.2)
  | .ok none => pure (some (.ok (.Err value.state.candidate.previous_state)),
      recordViewedMarker (source := source) .seal allocated.2)
  | .ok (some bytes) => erasedInitialSealing (source := source) decode writer value bytes allocated.2

/-- The actual ordered join uses the original allocator and commits its real returned P before the original suffix. -/
noncomputable def erasedInitialPrepare (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (plaintext : record_effects.SealPlaintextRequest) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) (Initial.Result Kernel) := fun before =>
  match plaintext with
  | .Single bytes => erasedInitialSealing (source := source) decode writer value bytes before
  | .Prefixed header application => do
    let allocated ← (erasedPlatformWork (source := source)
      ((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run)).run before
    erasedPrepareReply (source := source) decode writer value allocated

/-- The COMPLETE actual preparation has one joint original reply and full reached Word/P view. -/
theorem initial_prepare_view (direction : Direction) (position : Nat) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (plaintext : record_effects.SealPlaintextRequest) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (Initial.wordPrepare decode allocation writer value plaintext).run before =
      (erasedInitialPrepare (source := source) decode allocation writer value plaintext).run (slotView direction position before) := by
  cases plaintext with
  | Single bytes => exact initial_sealing_view direction position decode writer value bytes before
  | Prefixed header application =>
    have actual_run : (Initial.wordPrepare decode allocation writer value (.Prefixed header application)).run before =
        (do
          let allocated ← (platformWork ((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run)).run before
          match allocated.1 with
          | .fail error => ((do recordKind .seal false; pure (some (.fail error))) : ServiceM n source P KemSK (Initial.Result Kernel)).run allocated.2
          | .div => ((do recordKind .seal false; pure (some .div)) : ServiceM n source P KemSK (Initial.Result Kernel)).run allocated.2
          | .ok none => ((do recordKind .seal false; pure (some (.ok (.Err value.state.candidate.previous_state)))) : ServiceM n source P KemSK (Initial.Result Kernel)).run allocated.2
          | .ok (some bytes) => (Initial.wordSealing decode writer value bytes).run allocated.2) := by
      let next : RustM (Option (alloc.vec.Vec U8)) → ServiceM n source P KemSK (Initial.Result Kernel)
        | .fail error => do recordKind .seal false; pure (some (.fail error))
        | .div => do recordKind .seal false; pure (some .div)
        | .ok none => do recordKind .seal false; pure (some (.ok (.Err value.state.candidate.previous_state)))
        | .ok (some bytes) => Initial.wordSealing decode writer value bytes
      change ((platformWork ((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run) >>= next).run before) = _
      rw [StateT.run_bind]
      apply bind_congr
      intro allocated
      rcases allocated with ⟨reply, reached⟩
      cases reply with
      | fail error => rfl
      | div => rfl
      | ok reply => cases reply <;> rfl
    have viewed_run : (erasedInitialPrepare (source := source) decode allocation writer value (.Prefixed header application)).run
        (slotView direction position before) = (do
          let allocated ← (erasedPlatformWork (source := source)
            ((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run)).run (slotView direction position before)
          erasedPrepareReply (source := source) decode writer value allocated) := rfl
    rw [actual_run, viewed_run]
    rw [← platform_work_view direction position ((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run) before]
    simp only [StateT.run_bind, map_bind, bind_map_left]
    apply bind_congr
    intro allocated
    rcases allocated with ⟨reply, reached⟩
    have marker_run : (recordKind (n := n) (source := source) (P := P) (KemSK := KemSK) .seal false).run reached =
        pure ((), recordKindState .seal false reached) := rfl
    cases reply with
    | fail error =>
      simp only [erasedPrepareReply, marker_run, pure_bind, StateT.run_pure, map_pure, Prod.map, id_eq, record_marker_view]
    | div =>
      simp only [erasedPrepareReply, marker_run, pure_bind, StateT.run_pure, map_pure, Prod.map, id_eq, record_marker_view]
    | ok reply =>
      cases reply with
      | none =>
        simp only [erasedPrepareReply, marker_run, pure_bind, StateT.run_pure, map_pure, Prod.map, id_eq, record_marker_view]
      | some bytes => exact initial_sealing_view direction position decode writer value bytes reached

/-- The original client takes its exact actual sealPlaintext from the same Pending context. -/
noncomputable def erasedInitialClient (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) (Initial.Result Kernel) :=
  erasedInitialPrepare (source := source) decode allocation writer value
    (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext value.context)

/-- The entire original first-record client supplies its real prefix/Single dispatch internally. -/
theorem initial_client_view (direction : Direction) (position : Nat) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (Initial.wordClient decode allocation writer value).run before =
      (erasedInitialClient (source := source) decode allocation writer value).run (slotView direction position before) := by
  rw [Initial.client_word_run]
  exact initial_prepare_view direction position decode allocation writer value _ before

/-- Actual failed preparation is query-free; actual successful bytes enter the internally restricted original suffix. -/
theorem erased_prepare_reply_queries (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (allocated : RustM (Option (alloc.vec.Vec U8)) × SlotViewType n source P KemSK) :
    (erasedPrepareReply (source := source) decode writer value allocated).AllQueriesSatisfy RetainedServiceQuery := by
  rcases allocated with ⟨reply, reached⟩
  cases reply with
  | fail error => exact allQueriesSatisfy_pure _ _
  | div => exact allQueriesSatisfy_pure _ _
  | ok reply =>
    cases reply with
    | none => exact allQueriesSatisfy_pure _ _
    | some bytes => exact erased_initial_sealing_queries (source := source) decode writer value bytes reached

/-- The complete original fallible preparation supplies its own retained-query property. -/
theorem erased_initial_prepare_queries (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (plaintext : record_effects.SealPlaintextRequest) (before : SlotViewType n source P KemSK) :
    ((erasedInitialPrepare (source := source) decode allocation writer value plaintext).run before).AllQueriesSatisfy RetainedServiceQuery := by
  cases plaintext with
  | Single bytes => exact erased_initial_sealing_queries (source := source) decode writer value bytes before
  | Prefixed header application =>
    change (do
      let allocated ← (erasedPlatformWork (source := source)
        ((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run)).run before
      erasedPrepareReply (source := source) decode writer value allocated).AllQueriesSatisfy RetainedServiceQuery
    exact allQueriesSatisfy_bind (bundle_platform_queries
      ((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run) before)
      (erased_prepare_reply_queries (source := source) decode writer value)

/-- The exact original client context supplies that complete query restriction without a caller predicate. -/
theorem erased_initial_client_queries (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (before : SlotViewType n source P KemSK) :
    ((erasedInitialClient (source := source) decode allocation writer value).run before).AllQueriesSatisfy RetainedServiceQuery :=
  erased_initial_prepare_queries decode allocation writer value _ before

/-- The SAME actual original client obtains its compiler restriction through its proved complete free equality. -/
theorem actual_initial_client_queries (direction : Direction) (position : Nat) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel) (before : State n source P KemSK) :
    ((Initial.wordClient decode allocation writer value).run before).AllQueriesSatisfy RetainedServiceQuery := by
  have mapped : (Prod.map id (slotView direction position) <$>
      (Initial.wordClient decode allocation writer value).run before).AllQueriesSatisfy RetainedServiceQuery := by
    rw [initial_client_view]
    exact erased_initial_client_queries (source := source) decode allocation writer value _
  exact (finish_queries_map_iff RetainedServiceQuery _ _).mp mapped

/-- The complete original first-record client crosses the actual random compiler with all allocation and refusal branches. -/
theorem initial_client_compiled {K : Type} (keep : Pqxdh.Bytes → K)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Initial.wordClient decode allocation writer value).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position)
        ((erasedInitialClient (source := source) decode allocation writer value).run (slotView direction position before))))).run
      (next, replay.1, receiveView keep replay.2) :=
  finish_prefix_compiled keep fits decode crypto kdf world stop _ _ _
    (initial_client_view direction position decode allocation writer value before)
    (actual_initial_client_queries direction position decode allocation writer value before) (next, replay)

/-- The same entire original client preserves the approved stamp, actual allocation counter and replay state. -/
theorem initial_client_compiled_stamped {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Initial.wordClient decode allocation writer value).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position)
        ((erasedInitialClient (source := source) decode allocation writer value).run (slotView direction position before))))).run
      (next, replay.1, replay.2.1, receiveView keep replay.2.2) :=
  finish_prefix_compiled_stamped keep fits stamp respects decode crypto kdf world stop _ _ _
    (initial_client_view direction position decode allocation writer value before)
    (actual_initial_client_queries direction position decode allocation writer value before) (next, replay)

#guard_full_output_values initial_client_view includes [Initial.client_word_run, initial_prepare_view]
#guard_full_output_values initial_client_compiled includes [finish_prefix_compiled, initial_client_view, actual_initial_client_queries]
#guard_full_output_values initial_client_compiled_stamped includes [finish_prefix_compiled_stamped, initial_client_view, actual_initial_client_queries]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_prepare_reply_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_prepare_reply_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_initial_prepare_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_initial_prepare_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_initial_client_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_initial_client_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_initial_client_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_initial_client_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_compiled_stamped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPrepareReply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPrepareReply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedInitialPrepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedInitialPrepare

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_prepare_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_prepare_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedInitialClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedInitialClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_view
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
