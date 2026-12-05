-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureScheduledView
/-! The complete original Server schedule keeps its two bookkeeping updates, SAME retained root lookup and one original first-chain preparation jointly with the full reached local view. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual optional KDF charge and persistent marker retain all other projected coordinates. -/
def recordViewedKind (kind : RegistrationWorldAgreement.RecordCall) (chargeKdf : Bool)
    (before : SlotViewType n source P KemSK) : SlotViewType n source P KemSK :=
  let server := before.1.1.1
  let world := server.world.world
  let counts := fun key cache => if chargeKdf then { world.primitive.1 key cache with
    native := Function.update (world.primitive.1 key cache).native RawCtxMixedOwner.CallKind.kdf
      ((world.primitive.1 key cache).native .kdf + 1) } else world.primitive.1 key cache
  let marked := { server with world := { server.world with
    recordRequests := fun key cache => server.world.recordRequests key cache ++ [kind]
    world := { world with primitive := (counts, world.primitive.2) } } }
  ((replaceViewedServer (source := source) marked before.1.1, before.1.2.1, before.1.2.2), before.2)

/-- The same original charge/marker update commutes with the full current and saved view. -/
theorem record_kind_view (direction : Direction) (position : Nat)
    (kind : RegistrationWorldAgreement.RecordCall) (chargeKdf : Bool) (before : State n source P KemSK) :
    slotView direction position (recordKindState kind chargeKdf before) =
      recordViewedKind (source := source) kind chargeKdf (slotView direction position before) := rfl

/-- The literal schedule performs one original first-chain preparation after its two original marker updates. -/
theorem initial_schedule_run (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (request : InitialSpec.Domain) (before : State n source P KemSK) :
    (serverSchedule kdf request).run before =
      (fun born => ((match born with | none => .div | some value => initialPending request.2 value),
        recordKindState .ratchetKdf true (recordKindState .initialKdf false before))) <$>
        simulateQ cellQueries (prepareBirth kdf false (before.1.1.roots request.1)) := by
  have bind_apply {A B : Type} (work : ServiceM n source P KemSK A)
      (next : A → ServiceM n source P KemSK B) (state : State n source P KemSK) :
      (work >>= next) state = (do let actual ← work state; next actual.1 actual.2) := rfl
  simp only [serverSchedule, recordKind, referenceHandle, StateT.run, bind_apply, pure_bind, StateT.lift]
  simp only [← bind_pure_comp, bind_assoc, pure_bind]
  apply bind_congr
  intro born
  cases born <;> rfl

/-- The original preparation and Pending constructor run from the SAME retained root reference. -/
noncomputable def erasedServerSchedule (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (request : InitialSpec.Domain) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)
      (RustM (RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.Result
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel))) := fun before =>
  (fun born => ((match born with | none => .div | some value => initialPending request.2 value),
      recordViewedKind (source := source) .ratchetKdf true
        (recordViewedKind (source := source) .initialKdf false before))) <$>
    simulateQ cellQueries (prepareBirth kdf false (before.1.1.2.2.2.1 request.1))

/-- The COMPLETE actual schedule has one joint original reply and full reached local Word/P view. -/
theorem initial_schedule_view (direction : Direction) (position : Nat)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (request : InitialSpec.Domain) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (serverSchedule kdf request).run before =
      (erasedServerSchedule (source := source) kdf request).run (slotView direction position before) := by
  rw [initial_schedule_run]
  simp only [erasedServerSchedule, StateT.run, Functor.map_map]
  apply congrArg (fun post => post <$> simulateQ cellQueries
    (prepareBirth kdf false (before.1.1.roots request.1)))
  funext born
  apply Prod.ext
  · rfl
  · exact (record_kind_view direction position .ratchetKdf true
      (recordKindState .initialKdf false before)).trans
      (congrArg (recordViewedKind (source := source) .ratchetKdf true)
        (record_kind_view direction position .initialKdf false before))

/-- Actual schedule output support supplies its SAME initializer branch internally. -/
theorem initial_schedule_actual_pending (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (request : InitialSpec.Domain) (before : State n source P KemSK)
    (result : RustM (RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.Result
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)) × State n source P KemSK)
    (supported : result ∈ support ((serverSchedule kdf request).run before))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (accepted : result.1 = .ok (.Ok value)) :
    ∃ born, initialPending request.2 born = .ok (.Ok value) := by
  rw [initial_schedule_run] at supported
  simp only [support_map] at supported
  obtain ⟨born, _supported, rfl⟩ := supported
  cases born with
  | none => cases accepted
  | some born => exact ⟨born, accepted⟩

/-- The complete original schedule derives its retained-query property from the actual cell preparation. -/
theorem initial_schedule_queries (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (request : InitialSpec.Domain) (before : State n source P KemSK) :
    ((serverSchedule kdf request).run before).AllQueriesSatisfy RetainedServiceQuery := by
  rw [initial_schedule_run]
  exact (finish_queries_map_iff RetainedServiceQuery _ _).mpr (finish_cell_queries _)

/-- The projected schedule likewise has no selected raw-opening request. -/
theorem erased_initial_schedule_queries (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (request : InitialSpec.Domain) (before : SlotViewType n source P KemSK) :
    ((erasedServerSchedule (source := source) kdf request).run before).AllQueriesSatisfy RetainedServiceQuery := by
  change (_ <$> simulateQ cellQueries _).AllQueriesSatisfy RetainedServiceQuery
  exact (finish_queries_map_iff RetainedServiceQuery _ _).mpr (finish_cell_queries _)

/-- The COMPLETE actual schedule crosses the original random compiler with its original counters and Pending reply. -/
theorem initial_schedule_compiled {K : Type} (keep : Pqxdh.Bytes → K)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (request : InitialSpec.Domain) (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((serverSchedule kdf request).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position)
        ((erasedServerSchedule (source := source) kdf request).run (slotView direction position before))))).run
      (next, replay.1, receiveView keep replay.2) :=
  finish_prefix_compiled keep fits decode crypto kdf world stop _ _ _
    (initial_schedule_view direction position kdf request before)
    (initial_schedule_queries kdf request before) (next, replay)

/-- The SAME actual schedule preserves the approved stamp, allocation and replay counters jointly. -/
theorem initial_schedule_compiled_stamped {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (request : InitialSpec.Domain) (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((serverSchedule kdf request).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position)
        ((erasedServerSchedule (source := source) kdf request).run (slotView direction position before))))).run
      (next, replay.1, replay.2.1, receiveView keep replay.2.2) :=
  finish_prefix_compiled_stamped keep fits stamp respects decode crypto kdf world stop _ _ _
    (initial_schedule_view direction position kdf request before)
    (initial_schedule_queries kdf request before) (next, replay)

#guard_full_output_values initial_schedule_view includes [initial_schedule_run, record_kind_view]
#guard_full_output_values initial_schedule_compiled includes [finish_prefix_compiled, initial_schedule_view, initial_schedule_queries]
#guard_full_output_values initial_schedule_compiled_stamped includes [finish_prefix_compiled_stamped, initial_schedule_view, initial_schedule_queries]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_schedule_actual_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_schedule_actual_pending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_schedule_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_schedule_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_initial_schedule_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_initial_schedule_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_schedule_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_schedule_compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_schedule_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_schedule_compiled_stamped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordViewedKind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordViewedKind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_kind_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_kind_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_schedule_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_schedule_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerSchedule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerSchedule

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_schedule_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_schedule_view
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
