-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureScheduledWhole
/-! The complete original publication continuation and total initializer-result callback preserve one joint client result and its SAME reached Word/P state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
open RawCtxInterpretedOpening (Opening)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata : Type}
variable {I : Type} {base : OracleSpec I}

/-- LOCAL whole Pending equality transports the complete actual publication continuation from ONE joint client result. -/
theorem complete_initial_whole_erased_congr {K : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : pendingWholeFieldView keep left = pendingWholeFieldView keep right)
    (before : SlotViewType n source P KemSK) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((erasedCompleteInitial (source := source) decode allocation recordWriter credential writer control left).run before)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((erasedCompleteInitial (source := source) decode allocation recordWriter credential writer control right).run before)) := by
  change simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((erasedInitialClient (source := source) decode allocation recordWriter left).run before >>= fun result =>
        (erasedAfterRecord credential writer control result.1).run result.2)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((erasedInitialClient (source := source) decode allocation recordWriter right).run before >>= fun result =>
        (erasedAfterRecord credential writer control result.1).run result.2))
  simp only [simulateQ_bind]
  rw [initial_client_whole_erased_congr keep kdf world stop direction position fits decode allocation recordWriter
    left right fields before]

/-- The actual total initializer result supplies the success-branch relation internally, retaining all original Rust outcomes. -/
theorem after_schedule_whole_erased_congr {K : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (leftInitial rightInitial : RegistrationBoundKeySchedule.PublicInitial)
    (candidate : leftInitial.candidate = rightInitial.candidate) (binding : leftInitial.binding = rightInitial.binding)
    (born : RustM Kernel × RawCtxSelectedMessageKey.Slot)
    (whole : materialPlaintextView keep born.2
        (Pqxdh.LE64 leftInitial.candidate.key_id.val ++ TranscriptAuthParts.absSlice leftInitial.application) =
      materialPlaintextView keep born.2
        (Pqxdh.LE64 rightInitial.candidate.key_id.val ++ TranscriptAuthParts.absSlice rightInitial.application))
    (before : SlotViewType n source P KemSK) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((erasedAfterSchedule (source := source) decode allocation recordWriter credential writer control
        (initialPending leftInitial born)).run before)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((erasedAfterSchedule (source := source) decode allocation recordWriter credential writer control
        (initialPending rightInitial born)).run before)) := by
  rcases born with ⟨program, material⟩
  rcases initial_pending_registration_exact leftInitial (program, material) with
    ⟨leftBound, leftBinding, leftBytes, leftNormal⟩
  rcases initial_pending_registration_exact rightInitial (program, material) with
    ⟨rightBound, rightBinding, rightBytes, rightNormal⟩
  rw [leftNormal, rightNormal]
  cases program with
  | fail error => rfl
  | div => rfl
  | ok kernel =>
    exact complete_initial_whole_erased_congr keep kdf world stop direction position fits decode allocation recordWriter
      credential writer control _ _
      (initial_pending_whole_fields keep leftInitial rightInitial candidate binding (.ok kernel, material)
        _ _ leftNormal rightNormal whole) before

/-- The actual first-chain birth computed from its original root selector and fixed-world step. -/
noncomputable def initialBirth (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat)
    (rootHandle : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) :
    Option (RustM Kernel × RawCtxSelectedMessageKey.Slot) :=
  match RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf rootHandle with
  | none => none
  | some (first, second) =>
    let stepped := recordPureStep kdf world direction position first
    some (postBirth false stepped.1 second, stepped.2)

/-- Exact interpretation of the original birth; original charges are retained by the surrounding schedule. -/
theorem initial_birth_exact (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : Direction → Nat) (direction : Direction) (position : Nat)
    (rootHandle : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) :
    simulateQ (evaluateCells kdf world stop direction position)
      (simulateQ cellQueries (prepareBirth kdf false rootHandle)) =
      pure (initialBirth kdf world direction position rootHandle) := by
  cases equation : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf rootHandle with
  | none => simp only [prepareBirth, initialBirth, equation, simulateQ_pure]
  | some pair =>
    rcases pair with ⟨first, second⟩
    simp only [prepareBirth, initialBirth, equation, simulateQ_bind, simulateQ_pure]
    rw [record_pure_step]
    simp only [pure_bind]

/-- The actual root-selected material determines whether the original whole input is kept or remains known verbatim. -/
noncomputable def initialServiceInputView {K : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat)
    (rootHandle : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle)
    (initial : RegistrationBoundKeySchedule.PublicInitial) :=
  (initial.candidate, initial.binding,
    (initialBirth kdf world direction position rootHandle).map (fun born =>
      materialPlaintextView keep born.2
        (Pqxdh.LE64 initial.candidate.key_id.val ++ TranscriptAuthParts.absSlice initial.application)))

/-- The original schedule retains BOTH charged marker updates and its complete reached state with that SAME actual birth. -/
theorem initial_schedule_result_exact
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : Direction → Nat) (direction : Direction) (position : Nat)
    (reference : RegistrationNativeSecretWord.Key) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (before : SlotViewType n source P KemSK) :
    simulateQ (evaluateCells kdf world stop direction position)
      ((erasedServerSchedule (source := source) kdf (reference, initial)).run before) =
    pure ((match initialBirth kdf world direction position (before.1.1.2.2.2.1 reference) with
      | none => .div
      | some born => initialPending initial born),
      recordViewedKind (source := source) .ratchetKdf true
        (recordViewedKind (source := source) .initialKdf false before)) := by
  change simulateQ (evaluateCells kdf world stop direction position)
    ((fun born => ((match born with | none => RustM.div | some value => initialPending initial value),
      recordViewedKind (source := source) .ratchetKdf true
        (recordViewedKind (source := source) .initialKdf false before))) <$>
      simulateQ cellQueries (prepareBirth kdf false (before.1.1.2.2.2.1 reference))) = _
  rw [simulateQ_map, initial_birth_exact, map_pure]

/-- A fresh root uses exactly the first server-to-beacon material in the computed whole-input view. -/
theorem initial_service_input_root_view {K : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (initial : RegistrationBoundKeySchedule.PublicInitial) :
    initialServiceInputView keep kdf world direction position .root initial =
      (initial.candidate, initial.binding, some (materialPlaintextView keep
        (slotAt kdf world direction position .serverToBeacon 0)
        (Pqxdh.LE64 initial.candidate.key_id.val ++ TranscriptAuthParts.absSlice initial.application))) := rfl

/-- The original birth refuses every lineage root handle, so no application bytes enter its input view. -/
theorem initial_service_input_lineage_view {K : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (lineage : Direction) (index : Nat)
    (initial : RegistrationBoundKeySchedule.PublicInitial) :
    initialServiceInputView keep kdf world direction position (.lineage lineage index) initial =
      (initial.candidate, initial.binding, none) := rfl

/-- The actual root-selected whole input supplies every local Pending relation inside the total Build service. -/
theorem build_service_whole_erased_congr {K : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (left right : RegistrationBoundKeySchedule.PublicInitial)
    (before : SlotViewType n source P KemSK)
    (inputs : initialServiceInputView keep kdf world direction position (before.1.1.2.2.2.1 reference) left =
      initialServiceInputView keep kdf world direction position (before.1.1.2.2.2.1 reference) right) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((erasedBuildService (source := source) kdf decode allocation recordWriter credential writer control reference left).run before)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((erasedBuildService (source := source) kdf decode allocation recordWriter credential writer control reference right).run before)) := by
  have candidate : left.candidate = right.candidate := congrArg (fun value => value.1) inputs
  have binding : left.binding = right.binding := congrArg (fun value => value.2.1) inputs
  have whole := congrArg (fun value => value.2.2) inputs
  change simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((erasedServerSchedule (source := source) kdf (reference, left)).run before >>= fun result =>
        (erasedAfterSchedule decode allocation recordWriter credential writer control result.1).run result.2)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((erasedServerSchedule (source := source) kdf (reference, right)).run before >>= fun result =>
        (erasedAfterSchedule decode allocation recordWriter credential writer control result.1).run result.2))
  simp only [simulateQ_bind]
  rw [initial_schedule_result_exact, initial_schedule_result_exact]
  simp only [simulateQ_pure, pure_bind]
  cases equation : initialBirth kdf world direction position (before.1.1.2.2.2.1 reference) with
  | none => rfl
  | some born =>
    have material : materialPlaintextView keep born.2
        (Pqxdh.LE64 left.candidate.key_id.val ++ TranscriptAuthParts.absSlice left.application) =
      materialPlaintextView keep born.2
        (Pqxdh.LE64 right.candidate.key_id.val ++ TranscriptAuthParts.absSlice right.application) := by
      exact Option.some.inj (by simpa only [initialServiceInputView, equation, Option.map_some] using whole)
    exact after_schedule_whole_erased_congr keep kdf world stop direction position fits decode allocation recordWriter
      credential writer control left right candidate binding born material _

/-- The original total service uses its actual selected birth and one full reached-state result. -/
theorem build_service_whole_joint_congr {K : Type} (keep : Pqxdh.Bytes → K) (decode : RawDecoder)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (left right : RegistrationBoundKeySchedule.PublicInitial)
    (before after : State n source P KemSK)
    (entering : slotView direction position before = slotView direction position after)
    (inputs : initialServiceInputView keep kdf world direction position
        ((slotView direction position after).1.1.2.2.2.1 reference) left =
      initialServiceInputView keep kdf world direction position
        ((slotView direction position after).1.1.2.2.2.1 reference) right) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (Prod.map id (slotView direction position) <$>
        (Build.service kdf decode allocation recordWriter credential writer control reference left).run before)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (Prod.map id (slotView direction position) <$>
        (Build.service kdf decode allocation recordWriter credential writer control reference right).run after)) := by
  rw [build_service_view, build_service_view, entering]
  exact build_service_whole_erased_congr keep kdf world stop direction position fits decode allocation recordWriter
    credential writer control reference left right (slotView direction position after) inputs

/-- The actual ordinary compiler preserves the whole service result, full Word/P state and identical replay together. -/
theorem build_service_whole_compiled_congr {K : Type} (keep : Pqxdh.Bytes → K)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (left right : RegistrationBoundKeySchedule.PublicInitial)
    (before after : State n source P KemSK)
    (entering : slotView direction position before = slotView direction position after)
    (inputs : initialServiceInputView keep kdf world direction position
        ((slotView direction position after).1.1.2.2.2.1 reference) left =
      initialServiceInputView keep kdf world direction position
        ((slotView direction position after).1.1.2.2.2.1 reference) right)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Build.service kdf decode allocation recordWriter credential writer control reference left).run before))).run (next, replay) =
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Build.service kdf decode allocation recordWriter credential writer control reference right).run after))).run (next, replay) := by
  rw [build_service_compiled keep decode crypto kdf world stop direction position fits,
    build_service_compiled keep decode crypto kdf world stop direction position fits, entering]
  rw [build_service_whole_erased_congr keep kdf world stop direction position fits decode allocation recordWriter
    credential writer control reference left right (slotView direction position after) inputs]

/-- The same total service preserves the approved stamp, all counters and full reached state under the stamped compiler. -/
theorem build_service_whole_stamped_congr {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (left right : RegistrationBoundKeySchedule.PublicInitial)
    (before after : State n source P KemSK)
    (entering : slotView direction position before = slotView direction position after)
    (inputs : initialServiceInputView keep kdf world direction position
        ((slotView direction position after).1.1.2.2.2.1 reference) left =
      initialServiceInputView keep kdf world direction position
        ((slotView direction position after).1.1.2.2.2.1 reference) right)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Build.service kdf decode allocation recordWriter credential writer control reference left).run before))).run (next, replay) =
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Build.service kdf decode allocation recordWriter credential writer control reference right).run after))).run (next, replay) := by
  rw [build_service_compiled_stamped keep stamp respects decode crypto kdf world stop direction position fits,
    build_service_compiled_stamped keep stamp respects decode crypto kdf world stop direction position fits, entering]
  rw [build_service_whole_erased_congr keep kdf world stop direction position fits decode allocation recordWriter
    credential writer control reference left right (slotView direction position after) inputs]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.complete_initial_whole_erased_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.complete_initial_whole_erased_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_schedule_whole_erased_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_schedule_whole_erased_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialBirth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialBirth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_birth_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_birth_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialServiceInputView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialServiceInputView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_schedule_result_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_schedule_result_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_service_input_root_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_service_input_root_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_service_input_lineage_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_service_input_lineage_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_whole_erased_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_whole_erased_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_whole_joint_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_whole_joint_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_whole_compiled_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_whole_compiled_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_whole_stamped_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_whole_stamped_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.complete_initial_whole_erased_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_whole_erased_congr]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_schedule_whole_erased_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_pending_registration_exact,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_pending_whole_fields,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.complete_initial_whole_erased_congr]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_birth_exact includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_pure_step]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_schedule_result_exact includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_birth_exact]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_whole_erased_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_schedule_result_exact,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_schedule_whole_erased_congr]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_whole_joint_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_whole_erased_congr]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_whole_compiled_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_whole_erased_congr]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_whole_stamped_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_whole_erased_congr]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
