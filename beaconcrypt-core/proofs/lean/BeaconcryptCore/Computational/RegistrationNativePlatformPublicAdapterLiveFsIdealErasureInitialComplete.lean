-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureServerInstall
/-! The complete original first-record client continues through the SAME publication and typed insertion result. Outer refusal and every Rust branch remain distinct, with the full reached Word/P and compiler counters. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The actual optional/Rust continuation enters publication/insertion only for the SAME successful record. -/
noncomputable def erasedAfterRecord (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (outcome : Initial.Result Kernel) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)
      (Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState))) :=
  match outcome with
  | none => pure none
  | some (.fail error) => pure (some (.fail error))
  | some .div => pure (some .div)
  | some (.ok (.Err previous)) => pure (some (.ok (.Err previous)))
  | some (.ok (.Ok response)) => some <$> erasedPublishInstall credential writer control response

/-- The complete original afterRecord preserves each actual outcome and full reached local view. -/
theorem after_record_view (direction : Direction) (position : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (outcome : Initial.Result Kernel) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (Completion.afterRecord credential writer control outcome).run before =
      (erasedAfterRecord (source := source) credential writer control outcome).run (slotView direction position before) := by
  cases outcome with
  | none => simp only [Completion.afterRecord, erasedAfterRecord, StateT.run_pure, map_pure]; rfl
  | some outcome => cases outcome with
    | fail error | div => simp only [Completion.afterRecord, erasedAfterRecord, StateT.run_pure, map_pure]; rfl
    | ok value => cases value with
      | Err previous => simp only [Completion.afterRecord, erasedAfterRecord, StateT.run_pure, map_pure]; rfl
      | Ok response =>
        have mapped := congrArg (Functor.map (fun actual :
          RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) ×
            SlotViewType n source P KemSK => (some actual.1, actual.2)))
          (publish_install_view direction position credential writer control response before)
        simpa only [Completion.afterRecord, erasedAfterRecord, StateT.run_map,
          Functor.map_map, Prod.map, id_eq] using mapped

/-- Run the literal original first-record client and its SAME all-outcome suffix over the proved state maps. -/
noncomputable def erasedCompleteInitial (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)
      (Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState))) := do
  let record ← erasedInitialClient decode allocation recordWriter value
  erasedAfterRecord credential writer control record

/-- Complete original client/publication/installation threads the SAME record reply and reached state jointly. -/
theorem complete_initial_view (direction : Direction) (position : Nat) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
        (Completion.fromInitial decode allocation recordWriter credential writer control value).run before =
      (erasedCompleteInitial (source := source) decode allocation recordWriter credential writer control value).run
        (slotView direction position before) := by
  simp only [Completion.fromInitial, erasedCompleteInitial, StateT.run_bind, map_bind]
  rw [← initial_client_view direction position decode allocation recordWriter value before]
  simp only [bind_map_left]
  apply bind_congr
  intro actual
  exact after_record_view direction position credential writer control actual.1 actual.2

/-- The real all-outcome suffix supplies retained-query safety internally for every branch. -/
theorem erased_after_record_queries (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (outcome : Initial.Result Kernel) (before : SlotViewType n source P KemSK) :
    ((erasedAfterRecord (source := source) credential writer control outcome).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
  cases outcome with
  | none => exact allQueriesSatisfy_pure _ _
  | some outcome => cases outcome with
    | fail error | div => exact allQueriesSatisfy_pure _ _
    | ok value => cases value with
      | Err previous => exact allQueriesSatisfy_pure _ _
      | Ok response =>
        simpa only [erasedAfterRecord, StateT.run_map, finish_queries_map_iff] using
          erased_publish_install_queries credential writer control response before

/-- The SAME actual client and suffix discharge their complete retained-query restriction internally. -/
theorem erased_complete_initial_queries (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (before : SlotViewType n source P KemSK) :
    ((erasedCompleteInitial (source := source) decode allocation recordWriter credential writer control value).run before).AllQueriesSatisfy RetainedServiceQuery := by
  simp only [erasedCompleteInitial, StateT.run_bind]
  exact allQueriesSatisfy_bind (erased_initial_client_queries decode allocation recordWriter value before)
    (fun actual => erased_after_record_queries credential writer control actual.1 actual.2)

/-- The complete original client/publication/install sequence has no caller query certificate. -/
theorem complete_initial_queries (direction : Direction) (position : Nat) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (before : State n source P KemSK) :
    ((Completion.fromInitial decode allocation recordWriter credential writer control value).run before).AllQueriesSatisfy RetainedServiceQuery := by
  apply (finish_queries_map_iff RetainedServiceQuery (Prod.map id (slotView direction position)) _).mp
  rw [complete_initial_view]
  exact erased_complete_initial_queries decode allocation recordWriter credential writer control value _

/-- Entire original first-record/publication/installation crosses the random compiler with all actual counters. -/
theorem complete_initial_compiled {K : Type} (keep : Pqxdh.Bytes → K)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Completion.fromInitial decode allocation recordWriter credential writer control value).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position)
        ((erasedCompleteInitial (source := source) decode allocation recordWriter credential writer control value).run
          (slotView direction position before))))).run (next, replay.1, receiveView keep replay.2) :=
  finish_prefix_compiled keep fits decode crypto kdf world stop _ _ _
    (complete_initial_view direction position decode allocation recordWriter credential writer control value before)
    (complete_initial_queries direction position decode allocation recordWriter credential writer control value before) (next, replay)

/-- The SAME entire original sequence retains approved stamp and original allocation/replay counters jointly. -/
theorem complete_initial_compiled_stamped {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Completion.fromInitial decode allocation recordWriter credential writer control value).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position)
        ((erasedCompleteInitial (source := source) decode allocation recordWriter credential writer control value).run
          (slotView direction position before))))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2) :=
  finish_prefix_compiled_stamped keep fits stamp respects decode crypto kdf world stop _ _ _
    (complete_initial_view direction position decode allocation recordWriter credential writer control value before)
    (complete_initial_queries direction position decode allocation recordWriter credential writer control value before) (next, replay)

#guard_full_output_values complete_initial_view includes [initial_client_view, after_record_view]
#guard_full_output_values complete_initial_compiled includes [finish_prefix_compiled, complete_initial_view, complete_initial_queries]
#guard_full_output_values complete_initial_compiled_stamped includes [finish_prefix_compiled_stamped, complete_initial_view, complete_initial_queries]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAfterRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAfterRecord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_record_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_record_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedCompleteInitial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedCompleteInitial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.complete_initial_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.complete_initial_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_after_record_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_after_record_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_complete_initial_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_complete_initial_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.complete_initial_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.complete_initial_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.complete_initial_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.complete_initial_compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.complete_initial_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.complete_initial_compiled_stamped
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
