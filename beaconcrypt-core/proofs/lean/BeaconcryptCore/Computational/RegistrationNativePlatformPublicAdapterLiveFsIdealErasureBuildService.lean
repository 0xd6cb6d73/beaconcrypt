-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureInitialComplete
/-! The actual Server schedule supplies the SAME original Pending to its complete first-record/publication/installation service. Every Rust and outer refusal branch retains the reached Word/P and original compiler counters. -/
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

/-- The actual public service exposes exactly its original private afterSchedule branch at the reached state. -/
theorem build_service_run (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : State n source P KemSK) :
    (Build.service kdf decode allocation recordWriter credential writer control reference initial).run before = (do
      let actual ← (serverSchedule kdf (reference, initial)).run before
      match actual.1 with
      | .fail error => pure (some (.fail error), actual.2)
      | .div => pure (some .div, actual.2)
      | .ok (.Err previous) => pure (some (.ok (.Err previous)), actual.2)
      | .ok (.Ok pending) =>
        (Completion.fromInitial decode allocation recordWriter credential writer control pending).run actual.2) := by
  unfold Build.service
  rw [StateT.run_bind]
  apply bind_congr
  intro actual
  rcases actual with ⟨scheduled, reached⟩
  cases scheduled with
  | fail error | div => rfl
  | ok value => cases value <;> rfl

/-- Continue exactly the original scheduled outcome, without inventing a Pending or success witness. -/
noncomputable def erasedAfterSchedule (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (scheduled : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel) pqxdh.ServerState)) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)
      (Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState))) :=
  match scheduled with
  | .fail error => pure (some (.fail error))
  | .div => pure (some .div)
  | .ok (.Err previous) => pure (some (.ok (.Err previous)))
  | .ok (.Ok pending) => erasedCompleteInitial decode allocation recordWriter credential writer control pending

/-- The SAME actual scheduled computation enters the original complete body at its reached projected state. -/
noncomputable def erasedBuildService (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)
      (Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState))) := do
  let scheduled ← erasedServerSchedule kdf (reference, initial)
  erasedAfterSchedule decode allocation recordWriter credential writer control scheduled

/-- Entire original initialized schedule/client/publication/install service preserves its joint actual reply/full local view. -/
theorem build_service_view (direction : Direction) (position : Nat)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
        (Build.service kdf decode allocation recordWriter credential writer control reference initial).run before =
      (erasedBuildService (source := source) kdf decode allocation recordWriter credential writer control reference initial).run
        (slotView direction position before) := by
  rw [build_service_run]
  simp only [erasedBuildService, StateT.run_bind, map_bind]
  rw [← initial_schedule_view direction position kdf (reference, initial) before]
  simp only [bind_map_left]
  apply bind_congr
  intro actual
  rcases actual with ⟨scheduled, reached⟩
  cases scheduled with
  | fail error | div => simp only [erasedAfterSchedule, map_pure]; rfl
  | ok value => cases value with
    | Err previous => simp only [erasedAfterSchedule, map_pure]; rfl
    | Ok pending => exact complete_initial_view direction position decode allocation recordWriter credential writer control pending reached

/-- Original schedule and every actual body branch internally supply the complete retained-query restriction. -/
theorem erased_build_service_queries (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : SlotViewType n source P KemSK) :
    ((erasedBuildService (source := source) kdf decode allocation recordWriter credential writer control reference initial).run before).AllQueriesSatisfy RetainedServiceQuery := by
  have leaf : ∀ scheduled (reached : SlotViewType n source P KemSK),
      ((erasedAfterSchedule (source := source) decode allocation recordWriter credential writer control scheduled).run reached).AllQueriesSatisfy RetainedServiceQuery := by
    intro scheduled reached
    cases scheduled with
    | fail error | div => exact allQueriesSatisfy_pure _ _
    | ok value => cases value with
      | Err previous => exact allQueriesSatisfy_pure _ _
      | Ok pending => exact erased_complete_initial_queries decode allocation recordWriter credential writer control pending reached
  simp only [erasedBuildService, StateT.run_bind]
  exact allQueriesSatisfy_bind (erased_initial_schedule_queries kdf (reference, initial) before)
    (fun actual => leaf actual.1 actual.2)

/-- The entire original public service requires no caller whole-execution/query certificate. -/
theorem build_service_queries (direction : Direction) (position : Nat)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : State n source P KemSK) :
    ((Build.service kdf decode allocation recordWriter credential writer control reference initial).run before).AllQueriesSatisfy RetainedServiceQuery := by
  apply (finish_queries_map_iff RetainedServiceQuery (Prod.map id (slotView direction position)) _).mp
  rw [build_service_view]
  exact erased_build_service_queries kdf decode allocation recordWriter credential writer control reference initial _

/-- The complete original initialized service crosses the random compiler with its SAME actual scheduled/body results. -/
theorem build_service_compiled {K : Type} (keep : Pqxdh.Bytes → K)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Build.service kdf decode allocation recordWriter credential writer control reference initial).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position)
        ((erasedBuildService (source := source) kdf decode allocation recordWriter credential writer control reference initial).run
          (slotView direction position before))))).run (next, replay.1, receiveView keep replay.2) :=
  finish_prefix_compiled keep fits decode crypto kdf world stop _ _ _
    (build_service_view direction position kdf decode allocation recordWriter credential writer control reference initial before)
    (build_service_queries direction position kdf decode allocation recordWriter credential writer control reference initial before) (next, replay)

/-- The SAME initialized service preserves the approved stamp, allocation and replay coordinates jointly. -/
theorem build_service_compiled_stamped {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Build.service kdf decode allocation recordWriter credential writer control reference initial).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position)
        ((erasedBuildService (source := source) kdf decode allocation recordWriter credential writer control reference initial).run
          (slotView direction position before))))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2) :=
  finish_prefix_compiled_stamped keep fits stamp respects decode crypto kdf world stop _ _ _
    (build_service_view direction position kdf decode allocation recordWriter credential writer control reference initial before)
    (build_service_queries direction position kdf decode allocation recordWriter credential writer control reference initial before) (next, replay)

#guard_full_output_values build_service_view includes [build_service_run, initial_schedule_view, complete_initial_view]
#guard_full_output_values build_service_compiled includes [finish_prefix_compiled, build_service_view, build_service_queries]
#guard_full_output_values build_service_compiled_stamped includes [finish_prefix_compiled_stamped, build_service_view, build_service_queries]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAfterSchedule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAfterSchedule

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBuildService' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBuildService

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_build_service_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_build_service_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_compiled_stamped
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
